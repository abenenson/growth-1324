module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part346
public import Growth1324.Lower.Data.Facts.Slope.Part350
public import Growth1324.Lower.Data.Facts.Slope.Part354
public import Growth1324.Lower.Data.Facts.Slope.Part358
public import Growth1324.Lower.Data.Facts.Slope.Part362
public import Growth1324.Lower.Data.Facts.Slope.Part366
public import Growth1324.Lower.Data.Facts.Slope.Part370
public import Growth1324.Lower.Data.Facts.Slope.Part374
public import Growth1324.Lower.Data.Facts.Slope.Part378
public import Growth1324.Lower.Data.Facts.Slope.Part382
public import Growth1324.Lower.Data.Facts.Slope.Part386
public import Growth1324.Lower.Data.Facts.Slope.Part390
public import Growth1324.Lower.Data.Facts.Slope.Part394
public import Growth1324.Lower.Data.Facts.Slope.Part398
public import Growth1324.Lower.Data.Facts.Slope.Part402
public import Growth1324.Lower.Data.Facts.Slope.Part406
public import Growth1324.Lower.Data.Facts.Slope.Part410
public import Growth1324.Lower.Data.Facts.Slope.Part414
public import Growth1324.Lower.Data.Facts.Slope.Part418
public import Growth1324.Lower.Data.Facts.Slope.Part422
public import Growth1324.Lower.Data.Facts.Slope.Part426
public import Growth1324.Lower.Data.Facts.Slope.Part430
public import Growth1324.Lower.Data.Facts.Slope.Part434
public import Growth1324.Lower.Data.Facts.Slope.Part438
public import Growth1324.Lower.Data.Facts.Slope.Part442
public import Growth1324.Lower.Data.Facts.Slope.Part446
public import Growth1324.Lower.Data.Facts.Slope.Part450
public import Growth1324.Lower.Data.Facts.Slope.Part454
public import Growth1324.Lower.Data.Facts.Slope.Part458
public import Growth1324.Lower.Data.Facts.Slope.Part462
public import Growth1324.Lower.Data.Facts.Slope.Part466
public import Growth1324.Lower.Data.Facts.Slope.Part470
public import Growth1324.Lower.Data.Facts.Slope.Part474
public import Growth1324.Lower.Data.Facts.Slope.Part478
public import Growth1324.Lower.Data.Facts.Slope.Part482
public import Growth1324.Lower.Data.Facts.Slope.Part486
public import Growth1324.Lower.Data.Facts.Slope.Part490
public import Growth1324.Lower.Data.Facts.Slope.Part494
public import Growth1324.Lower.Data.Facts.Slope.Part498
public import Growth1324.Lower.Data.Facts.Slope.Part502
public import Growth1324.Lower.Data.Facts.Slope.Part506
public import Growth1324.Lower.Data.Facts.Slope.Part510
public import Growth1324.Lower.Data.Facts.Slope.Part514

/-! # Spans of 43 pages, 346 to 514

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list346 : List Wide := [Page346.cells3460,Page346.cells3461,Page346.cells3462,Page346.cells3463,Page346.cells3464,Page346.cells3465,Page346.cells3466,Page346.cells3467,Page346.cells3468,Page346.cells3469]

noncomputable def total346 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17750223265)),(.ofNat (nat_lit 17750255277)),true⟩,⟨(.ofNat (nat_lit 46415701942)),(.ofNat (nat_lit 46415733956)),true⟩,⟨(.ofNat (nat_lit 130996642043083)),(.ofNat (nat_lit 130996642075098)),true⟩,⟨(.ofNat (nat_lit 47750246255791)),(.ofNat (nat_lit 47750246287804)),true⟩,⟨(.ofNat (nat_lit 10606745553484)),(.ofNat (nat_lit 10606745585495)),true⟩,⟨(.ofNat (nat_lit 18534399680997)),(.ofNat (nat_lit 18534399713010)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1149218146158233)),(.ofNat (nat_lit 1149218146848267)),true⟩,⟨(.ofNat (nat_lit 422539335478514)),(.ofNat (nat_lit 422539335800186)),true⟩,⟨(.ofNat (nat_lit 94349272492834)),(.ofNat (nat_lit 94349272598830)),true⟩,⟨(.ofNat (nat_lit 161732119489217)),(.ofNat (nat_lit 161732119639281)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 26634692)),(.ofNat (nat_lit 26666702)),true⟩,⟨(.ofNat (nat_lit 64296446)),(.ofNat (nat_lit 64328456)),true⟩,⟨(.ofNat (nat_lit 40029200980)),(.ofNat (nat_lit 40029232990)),true⟩,⟨(.ofNat (nat_lit 18950395744)),(.ofNat (nat_lit 18950427754)),true⟩,⟨(.ofNat (nat_lit 4405140309)),(.ofNat (nat_lit 4405172319)),true⟩,⟨(.ofNat (nat_lit 9147089380)),(.ofNat (nat_lit 9147121390)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 343638157145)),(.ofNat (nat_lit 343638189306)),true⟩,⟨(.ofNat (nat_lit 153944684611)),(.ofNat (nat_lit 153944716693)),true⟩,⟨(.ofNat (nat_lit 35023338639)),(.ofNat (nat_lit 35023370665)),true⟩,⟨(.ofNat (nat_lit 70108906867)),(.ofNat (nat_lit 70108938914)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 285573343752538607866)),(.ofNat (nat_lit 285573343752538610588)),true⟩⟩

theorem page346 : Span 3460 3470 list346 total346 :=
  ⟨.link (by decide +kernel) Page346.sums3460 <|
    .link (by decide +kernel) Page346.sums3461 <|
    .link (by decide +kernel) Page346.sums3462 <|
    .link (by decide +kernel) Page346.sums3463 <|
    .link (by decide +kernel) Page346.sums3464 <|
    .link (by decide +kernel) Page346.sums3465 <|
    .link (by decide +kernel) Page346.sums3466 <|
    .link (by decide +kernel) Page346.sums3467 <|
    .link (by decide +kernel) Page346.sums3468 <|
    .link (by decide +kernel) Page346.sums3469 <| .nil 3470,
    by decide +kernel⟩

noncomputable def list350 : List Wide := [Page350.cells3500,Page350.cells3501,Page350.cells3502,Page350.cells3503,Page350.cells3504,Page350.cells3505,Page350.cells3506,Page350.cells3507,Page350.cells3508,Page350.cells3509]

noncomputable def total350 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17589948646)),(.ofNat (nat_lit 17589980660)),true⟩,⟨(.ofNat (nat_lit 45851546970)),(.ofNat (nat_lit 45851578981)),true⟩,⟨(.ofNat (nat_lit 135368511388525)),(.ofNat (nat_lit 135368511420536)),true⟩,⟨(.ofNat (nat_lit 48914991406182)),(.ofNat (nat_lit 48914991438195)),true⟩,⟨(.ofNat (nat_lit 11024716446939)),(.ofNat (nat_lit 11024716478951)),true⟩,⟨(.ofNat (nat_lit 18777593718567)),(.ofNat (nat_lit 18777593750580)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1163916211839264)),(.ofNat (nat_lit 1163916212527654)),true⟩,⟨(.ofNat (nat_lit 425584818753730)),(.ofNat (nat_lit 425584819075524)),true⟩,⟨(.ofNat (nat_lit 96183298692467)),(.ofNat (nat_lit 96183298799174)),true⟩,⟨(.ofNat (nat_lit 161766501722019)),(.ofNat (nat_lit 161766501872003)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8668364)),(.ofNat (nat_lit 8700374)),true⟩,⟨(.ofNat (nat_lit 21069256)),(.ofNat (nat_lit 21101266)),true⟩,⟨(.ofNat (nat_lit 18066991783)),(.ofNat (nat_lit 18067023793)),true⟩,⟨(.ofNat (nat_lit 8175213076)),(.ofNat (nat_lit 8175245086)),true⟩,⟨(.ofNat (nat_lit 2064798020)),(.ofNat (nat_lit 2064830030)),true⟩,⟨(.ofNat (nat_lit 3839753779)),(.ofNat (nat_lit 3839785789)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 168951554397)),(.ofNat (nat_lit 168951586482)),true⟩,⟨(.ofNat (nat_lit 72736934787)),(.ofNat (nat_lit 72736966832)),true⟩,⟨(.ofNat (nat_lit 18029621601)),(.ofNat (nat_lit 18029653619)),true⟩,⟨(.ofNat (nat_lit 32354601332)),(.ofNat (nat_lit 32354633358)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 264468349439959575876)),(.ofNat (nat_lit 264468349439959578596)),true⟩⟩

theorem page350 : Span 3500 3510 list350 total350 :=
  ⟨.link (by decide +kernel) Page350.sums3500 <|
    .link (by decide +kernel) Page350.sums3501 <|
    .link (by decide +kernel) Page350.sums3502 <|
    .link (by decide +kernel) Page350.sums3503 <|
    .link (by decide +kernel) Page350.sums3504 <|
    .link (by decide +kernel) Page350.sums3505 <|
    .link (by decide +kernel) Page350.sums3506 <|
    .link (by decide +kernel) Page350.sums3507 <|
    .link (by decide +kernel) Page350.sums3508 <|
    .link (by decide +kernel) Page350.sums3509 <| .nil 3510,
    by decide +kernel⟩

noncomputable def list354 : List Wide := [Page354.cells3540,Page354.cells3541,Page354.cells3542,Page354.cells3543,Page354.cells3544,Page354.cells3545,Page354.cells3546,Page354.cells3547,Page354.cells3548,Page354.cells3549]

noncomputable def total354 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18904555752)),(.ofNat (nat_lit 18904587763)),true⟩,⟨(.ofNat (nat_lit 49077582976)),(.ofNat (nat_lit 49077614991)),true⟩,⟨(.ofNat (nat_lit 147558373946719)),(.ofNat (nat_lit 147558373978735)),true⟩,⟨(.ofNat (nat_lit 53025286368922)),(.ofNat (nat_lit 53025286400935)),true⟩,⟨(.ofNat (nat_lit 11924945383375)),(.ofNat (nat_lit 11924945415387)),true⟩,⟨(.ofNat (nat_lit 20135448492428)),(.ofNat (nat_lit 20135448524441)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1243469376554894)),(.ofNat (nat_lit 1243469377289414)),true⟩,⟨(.ofNat (nat_lit 453387851099437)),(.ofNat (nat_lit 453387851441749)),true⟩,⟨(.ofNat (nat_lit 102294805936579)),(.ofNat (nat_lit 102294806048627)),true⟩,⟨(.ofNat (nat_lit 171204178160599)),(.ofNat (nat_lit 171204178318600)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 37699052)),(.ofNat (nat_lit 37731062)),true⟩,⟨(.ofNat (nat_lit 90934323)),(.ofNat (nat_lit 90966333)),true⟩,⟨(.ofNat (nat_lit 124127447193)),(.ofNat (nat_lit 124127479203)),true⟩,⟨(.ofNat (nat_lit 57535802905)),(.ofNat (nat_lit 57535834915)),true⟩,⟨(.ofNat (nat_lit 13787379044)),(.ofNat (nat_lit 13787411054)),true⟩,⟨(.ofNat (nat_lit 26381994395)),(.ofNat (nat_lit 26382026405)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1281916702368)),(.ofNat (nat_lit 1281916735111)),true⟩,⟨(.ofNat (nat_lit 567725831678)),(.ofNat (nat_lit 567725864024)),true⟩,⟨(.ofNat (nat_lit 133223871939)),(.ofNat (nat_lit 133223904029)),true⟩,⟨(.ofNat (nat_lit 248192426268)),(.ofNat (nat_lit 248192458428)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 297809863055043972192)),(.ofNat (nat_lit 297809863055043974912)),true⟩⟩

theorem page354 : Span 3540 3550 list354 total354 :=
  ⟨.link (by decide +kernel) Page354.sums3540 <|
    .link (by decide +kernel) Page354.sums3541 <|
    .link (by decide +kernel) Page354.sums3542 <|
    .link (by decide +kernel) Page354.sums3543 <|
    .link (by decide +kernel) Page354.sums3544 <|
    .link (by decide +kernel) Page354.sums3545 <|
    .link (by decide +kernel) Page354.sums3546 <|
    .link (by decide +kernel) Page354.sums3547 <|
    .link (by decide +kernel) Page354.sums3548 <|
    .link (by decide +kernel) Page354.sums3549 <| .nil 3550,
    by decide +kernel⟩

noncomputable def list358 : List Wide := [Page358.cells3580,Page358.cells3581,Page358.cells3582,Page358.cells3583,Page358.cells3584,Page358.cells3585,Page358.cells3586,Page358.cells3587,Page358.cells3588,Page358.cells3589]

noncomputable def total358 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11139153703)),(.ofNat (nat_lit 11139185714)),true⟩,⟨(.ofNat (nat_lit 29947679063)),(.ofNat (nat_lit 29947711074)),true⟩,⟨(.ofNat (nat_lit 138371650732970)),(.ofNat (nat_lit 138371650764981)),true⟩,⟨(.ofNat (nat_lit 50775292952416)),(.ofNat (nat_lit 50775292984428)),true⟩,⟨(.ofNat (nat_lit 11040290696577)),(.ofNat (nat_lit 11040290728587)),true⟩,⟨(.ofNat (nat_lit 19637800560673)),(.ofNat (nat_lit 19637800592683)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1498396164242297)),(.ofNat (nat_lit 1498396165241622)),true⟩,⟨(.ofNat (nat_lit 548130643136030)),(.ofNat (nat_lit 548130643572199)),true⟩,⟨(.ofNat (nat_lit 119845324806840)),(.ofNat (nat_lit 119845324937869)),true⟩,⟨(.ofNat (nat_lit 207419397894779)),(.ofNat (nat_lit 207419398087213)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 100274770)),(.ofNat (nat_lit 100306780)),true⟩,⟨(.ofNat (nat_lit 243346116)),(.ofNat (nat_lit 243378126)),true⟩,⟨(.ofNat (nat_lit 409393329319)),(.ofNat (nat_lit 409393361331)),true⟩,⟨(.ofNat (nat_lit 195579201455)),(.ofNat (nat_lit 195579233465)),true⟩,⟨(.ofNat (nat_lit 41520819596)),(.ofNat (nat_lit 41520851606)),true⟩,⟨(.ofNat (nat_lit 86399121329)),(.ofNat (nat_lit 86399153339)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4435558283340)),(.ofNat (nat_lit 4435558318070)),true⟩,⟨(.ofNat (nat_lit 2022692549713)),(.ofNat (nat_lit 2022692582992)),true⟩,⟨(.ofNat (nat_lit 419238192976)),(.ofNat (nat_lit 419238225246)),true⟩,⟨(.ofNat (nat_lit 850679959710)),(.ofNat (nat_lit 850679992252)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 161639414790391838811)),(.ofNat (nat_lit 161639414790391841532)),true⟩⟩

theorem page358 : Span 3580 3590 list358 total358 :=
  ⟨.link (by decide +kernel) Page358.sums3580 <|
    .link (by decide +kernel) Page358.sums3581 <|
    .link (by decide +kernel) Page358.sums3582 <|
    .link (by decide +kernel) Page358.sums3583 <|
    .link (by decide +kernel) Page358.sums3584 <|
    .link (by decide +kernel) Page358.sums3585 <|
    .link (by decide +kernel) Page358.sums3586 <|
    .link (by decide +kernel) Page358.sums3587 <|
    .link (by decide +kernel) Page358.sums3588 <|
    .link (by decide +kernel) Page358.sums3589 <| .nil 3590,
    by decide +kernel⟩

noncomputable def list362 : List Wide := [Page362.cells3620,Page362.cells3621,Page362.cells3622,Page362.cells3623,Page362.cells3624,Page362.cells3625,Page362.cells3626,Page362.cells3627,Page362.cells3628,Page362.cells3629]

noncomputable def total362 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13911521545)),(.ofNat (nat_lit 13911553555)),true⟩,⟨(.ofNat (nat_lit 36780005719)),(.ofNat (nat_lit 36780037731)),true⟩,⟨(.ofNat (nat_lit 141944485385859)),(.ofNat (nat_lit 141944485417871)),true⟩,⟨(.ofNat (nat_lit 51015567798693)),(.ofNat (nat_lit 51015567830706)),true⟩,⟨(.ofNat (nat_lit 11485881464214)),(.ofNat (nat_lit 11485881496228)),true⟩,⟨(.ofNat (nat_lit 19443561060386)),(.ofNat (nat_lit 19443561092398)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1373880260393089)),(.ofNat (nat_lit 1373880261253127)),true⟩,⟨(.ofNat (nat_lit 497847654447289)),(.ofNat (nat_lit 497847654832776)),true⟩,⟨(.ofNat (nat_lit 111970620816006)),(.ofNat (nat_lit 111970620937458)),true⟩,⟨(.ofNat (nat_lit 187393992509311)),(.ofNat (nat_lit 187393992682996)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 97310787)),(.ofNat (nat_lit 97342797)),true⟩,⟨(.ofNat (nat_lit 234568658)),(.ofNat (nat_lit 234600668)),true⟩,⟨(.ofNat (nat_lit 262208085300)),(.ofNat (nat_lit 262208117310)),true⟩,⟨(.ofNat (nat_lit 115187413615)),(.ofNat (nat_lit 115187445625)),true⟩,⟨(.ofNat (nat_lit 29754177927)),(.ofNat (nat_lit 29754209937)),true⟩,⟨(.ofNat (nat_lit 51922976818)),(.ofNat (nat_lit 51923008828)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2549864533507)),(.ofNat (nat_lit 2549864566865)),true⟩,⟨(.ofNat (nat_lit 1071247225106)),(.ofNat (nat_lit 1071247257704)),true⟩,⟨(.ofNat (nat_lit 270287792843)),(.ofNat (nat_lit 270287825003)),true⟩,⟨(.ofNat (nat_lit 458701356712)),(.ofNat (nat_lit 458701388979)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 210070920288721924852)),(.ofNat (nat_lit 210070920288721927572)),true⟩⟩

theorem page362 : Span 3620 3630 list362 total362 :=
  ⟨.link (by decide +kernel) Page362.sums3620 <|
    .link (by decide +kernel) Page362.sums3621 <|
    .link (by decide +kernel) Page362.sums3622 <|
    .link (by decide +kernel) Page362.sums3623 <|
    .link (by decide +kernel) Page362.sums3624 <|
    .link (by decide +kernel) Page362.sums3625 <|
    .link (by decide +kernel) Page362.sums3626 <|
    .link (by decide +kernel) Page362.sums3627 <|
    .link (by decide +kernel) Page362.sums3628 <|
    .link (by decide +kernel) Page362.sums3629 <| .nil 3630,
    by decide +kernel⟩

noncomputable def list366 : List Wide := [Page366.cells3660,Page366.cells3661,Page366.cells3662,Page366.cells3663,Page366.cells3664,Page366.cells3665,Page366.cells3666,Page366.cells3667,Page366.cells3668,Page366.cells3669]

noncomputable def total366 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 24357692871)),(.ofNat (nat_lit 24357724884)),true⟩,⟨(.ofNat (nat_lit 63615707799)),(.ofNat (nat_lit 63615739812)),true⟩,⟨(.ofNat (nat_lit 222276395753902)),(.ofNat (nat_lit 222276395785914)),true⟩,⟨(.ofNat (nat_lit 79585351687958)),(.ofNat (nat_lit 79585351719970)),true⟩,⟨(.ofNat (nat_lit 18039969653954)),(.ofNat (nat_lit 18039969685967)),true⟩,⟨(.ofNat (nat_lit 30096623805013)),(.ofNat (nat_lit 30096623837026)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1937178594420259)),(.ofNat (nat_lit 1937178595558253)),true⟩,⟨(.ofNat (nat_lit 703127494033064)),(.ofNat (nat_lit 703127494549111)),true⟩,⟨(.ofNat (nat_lit 159444255289240)),(.ofNat (nat_lit 159444255445902)),true⟩,⟨(.ofNat (nat_lit 264298536062606)),(.ofNat (nat_lit 264298536290192)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 70168196)),(.ofNat (nat_lit 70200207)),true⟩,⟨(.ofNat (nat_lit 170262891)),(.ofNat (nat_lit 170294901)),true⟩,⟨(.ofNat (nat_lit 113135618823)),(.ofNat (nat_lit 113135650834)),true⟩,⟨(.ofNat (nat_lit 49746595848)),(.ofNat (nat_lit 49746627858)),true⟩,⟨(.ofNat (nat_lit 13097468872)),(.ofNat (nat_lit 13097500882)),true⟩,⟨(.ofNat (nat_lit 22510955607)),(.ofNat (nat_lit 22510987617)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 945559885436)),(.ofNat (nat_lit 945559917817)),true⟩,⟨(.ofNat (nat_lit 393397415785)),(.ofNat (nat_lit 393397447956)),true⟩,⟨(.ofNat (nat_lit 101165992432)),(.ofNat (nat_lit 101166024485)),true⟩,⟨(.ofNat (nat_lit 167420531101)),(.ofNat (nat_lit 167420563183)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 318030244616686925599)),(.ofNat (nat_lit 318030244616686928319)),true⟩⟩

theorem page366 : Span 3660 3670 list366 total366 :=
  ⟨.link (by decide +kernel) Page366.sums3660 <|
    .link (by decide +kernel) Page366.sums3661 <|
    .link (by decide +kernel) Page366.sums3662 <|
    .link (by decide +kernel) Page366.sums3663 <|
    .link (by decide +kernel) Page366.sums3664 <|
    .link (by decide +kernel) Page366.sums3665 <|
    .link (by decide +kernel) Page366.sums3666 <|
    .link (by decide +kernel) Page366.sums3667 <|
    .link (by decide +kernel) Page366.sums3668 <|
    .link (by decide +kernel) Page366.sums3669 <| .nil 3670,
    by decide +kernel⟩

noncomputable def list370 : List Wide := [Page370.cells3700,Page370.cells3701,Page370.cells3702,Page370.cells3703,Page370.cells3704,Page370.cells3705,Page370.cells3706,Page370.cells3707,Page370.cells3708,Page370.cells3709]

noncomputable def total370 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 21560138377)),(.ofNat (nat_lit 21560170393)),true⟩,⟨(.ofNat (nat_lit 55288289143)),(.ofNat (nat_lit 55288321156)),true⟩,⟨(.ofNat (nat_lit 169305743487825)),(.ofNat (nat_lit 169305743519840)),true⟩,⟨(.ofNat (nat_lit 59447127375604)),(.ofNat (nat_lit 59447127407617)),true⟩,⟨(.ofNat (nat_lit 13595410162815)),(.ofNat (nat_lit 13595410194831)),true⟩,⟨(.ofNat (nat_lit 21923673952763)),(.ofNat (nat_lit 21923673984775)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1224732228524011)),(.ofNat (nat_lit 1224732229197958)),true⟩,⟨(.ofNat (nat_lit 441528897228722)),(.ofNat (nat_lit 441528897554329)),true⟩,⟨(.ofNat (nat_lit 101630934921124)),(.ofNat (nat_lit 101630935031216)),true⟩,⟨(.ofNat (nat_lit 164147870649090)),(.ofNat (nat_lit 164147870801173)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 468)),(.ofNat (nat_lit 32478)),true⟩,⟨(.ofNat (nat_lit 33560)),(.ofNat (nat_lit 65570)),true⟩,⟨(.ofNat (nat_lit 490094504)),(.ofNat (nat_lit 490126514)),true⟩,⟨(.ofNat (nat_lit 191879610)),(.ofNat (nat_lit 191911620)),true⟩,⟨(.ofNat (nat_lit 53818345)),(.ofNat (nat_lit 53850355)),true⟩,⟨(.ofNat (nat_lit 80100560)),(.ofNat (nat_lit 80132570)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5613024278)),(.ofNat (nat_lit 5613056290)),true⟩,⟨(.ofNat (nat_lit 2135256689)),(.ofNat (nat_lit 2135288701)),true⟩,⟨(.ofNat (nat_lit 586898867)),(.ofNat (nat_lit 586930877)),true⟩,⟨(.ofNat (nat_lit 860432800)),(.ofNat (nat_lit 860464811)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 328524034233639350279)),(.ofNat (nat_lit 328524034233639353000)),true⟩⟩

theorem page370 : Span 3700 3710 list370 total370 :=
  ⟨.link (by decide +kernel) Page370.sums3700 <|
    .link (by decide +kernel) Page370.sums3701 <|
    .link (by decide +kernel) Page370.sums3702 <|
    .link (by decide +kernel) Page370.sums3703 <|
    .link (by decide +kernel) Page370.sums3704 <|
    .link (by decide +kernel) Page370.sums3705 <|
    .link (by decide +kernel) Page370.sums3706 <|
    .link (by decide +kernel) Page370.sums3707 <|
    .link (by decide +kernel) Page370.sums3708 <|
    .link (by decide +kernel) Page370.sums3709 <| .nil 3710,
    by decide +kernel⟩

noncomputable def list374 : List Wide := [Page374.cells3740,Page374.cells3741,Page374.cells3742,Page374.cells3743,Page374.cells3744,Page374.cells3745,Page374.cells3746,Page374.cells3747,Page374.cells3748,Page374.cells3749]

noncomputable def total374 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 29055754205)),(.ofNat (nat_lit 29055786222)),true⟩,⟨(.ofNat (nat_lit 74278886302)),(.ofNat (nat_lit 74278918315)),true⟩,⟨(.ofNat (nat_lit 290844953077179)),(.ofNat (nat_lit 290844953109193)),true⟩,⟨(.ofNat (nat_lit 101302989985215)),(.ofNat (nat_lit 101302990017228)),true⟩,⟨(.ofNat (nat_lit 23141255584362)),(.ofNat (nat_lit 23141255616377)),true⟩,⟨(.ofNat (nat_lit 36706853288481)),(.ofNat (nat_lit 36706853320493)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2037991902147978)),(.ofNat (nat_lit 2037991903235265)),true⟩,⟨(.ofNat (nat_lit 731433750736992)),(.ofNat (nat_lit 731433751254235)),true⟩,⟨(.ofNat (nat_lit 168524809221683)),(.ofNat (nat_lit 168524809383265)),true⟩,⟨(.ofNat (nat_lit 268992273668329)),(.ofNat (nat_lit 268992273898323)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3770613)),(.ofNat (nat_lit 3802623)),true⟩,⟨(.ofNat (nat_lit 9217974)),(.ofNat (nat_lit 9249984)),true⟩,⟨(.ofNat (nat_lit 15638763398)),(.ofNat (nat_lit 15638795408)),true⟩,⟨(.ofNat (nat_lit 5953092831)),(.ofNat (nat_lit 5953124841)),true⟩,⟨(.ofNat (nat_lit 1691607098)),(.ofNat (nat_lit 1691639108)),true⟩,⟨(.ofNat (nat_lit 2376292831)),(.ofNat (nat_lit 2376324841)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 144564139653)),(.ofNat (nat_lit 144564171725)),true⟩,⟨(.ofNat (nat_lit 53200760318)),(.ofNat (nat_lit 53200792351)),true⟩,⟨(.ofNat (nat_lit 14697299072)),(.ofNat (nat_lit 14697331088)),true⟩,⟨(.ofNat (nat_lit 20313581402)),(.ofNat (nat_lit 20313613422)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 377544729370910963579)),(.ofNat (nat_lit 377544729370910966300)),true⟩⟩

theorem page374 : Span 3740 3750 list374 total374 :=
  ⟨.link (by decide +kernel) Page374.sums3740 <|
    .link (by decide +kernel) Page374.sums3741 <|
    .link (by decide +kernel) Page374.sums3742 <|
    .link (by decide +kernel) Page374.sums3743 <|
    .link (by decide +kernel) Page374.sums3744 <|
    .link (by decide +kernel) Page374.sums3745 <|
    .link (by decide +kernel) Page374.sums3746 <|
    .link (by decide +kernel) Page374.sums3747 <|
    .link (by decide +kernel) Page374.sums3748 <|
    .link (by decide +kernel) Page374.sums3749 <| .nil 3750,
    by decide +kernel⟩

noncomputable def list378 : List Wide := [Page378.cells3780,Page378.cells3781,Page378.cells3782,Page378.cells3783,Page378.cells3784,Page378.cells3785,Page378.cells3786,Page378.cells3787,Page378.cells3788,Page378.cells3789]

noncomputable def total378 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15773699941)),(.ofNat (nat_lit 15773731951)),true⟩,⟨(.ofNat (nat_lit 42279579636)),(.ofNat (nat_lit 42279611647)),true⟩,⟨(.ofNat (nat_lit 202813051941488)),(.ofNat (nat_lit 202813051973499)),true⟩,⟨(.ofNat (nat_lit 73983549705065)),(.ofNat (nat_lit 73983549737076)),true⟩,⟨(.ofNat (nat_lit 16313736494460)),(.ofNat (nat_lit 16313736526471)),true⟩,⟨(.ofNat (nat_lit 28386139379476)),(.ofNat (nat_lit 28386139411488)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2177343394426303)),(.ofNat (nat_lit 2177343395852901)),true⟩,⟨(.ofNat (nat_lit 793369734170463)),(.ofNat (nat_lit 793369734785051)),true⟩,⟨(.ofNat (nat_lit 175206961119645)),(.ofNat (nat_lit 175206961295387)),true⟩,⟨(.ofNat (nat_lit 298653096928482)),(.ofNat (nat_lit 298653097191304)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 612713945)),(.ofNat (nat_lit 612745955)),true⟩,⟨(.ofNat (nat_lit 1478876666)),(.ofNat (nat_lit 1478908677)),true⟩,⟨(.ofNat (nat_lit 1657384231308)),(.ofNat (nat_lit 1657384263318)),true⟩,⟨(.ofNat (nat_lit 769219838979)),(.ofNat (nat_lit 769219870989)),true⟩,⟨(.ofNat (nat_lit 179189866015)),(.ofNat (nat_lit 179189898025)),true⟩,⟨(.ofNat (nat_lit 336257182897)),(.ofNat (nat_lit 336257214907)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16252121606947)),(.ofNat (nat_lit 16252121648095)),true⟩,⟨(.ofNat (nat_lit 7164603454891)),(.ofNat (nat_lit 7164603491024)),true⟩,⟨(.ofNat (nat_lit 1629946134497)),(.ofNat (nat_lit 1629946167447)),true⟩,⟨(.ofNat (nat_lit 2960054987009)),(.ofNat (nat_lit 2960055020726)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 181344232210266939911)),(.ofNat (nat_lit 181344232210266942631)),true⟩⟩

theorem page378 : Span 3780 3790 list378 total378 :=
  ⟨.link (by decide +kernel) Page378.sums3780 <|
    .link (by decide +kernel) Page378.sums3781 <|
    .link (by decide +kernel) Page378.sums3782 <|
    .link (by decide +kernel) Page378.sums3783 <|
    .link (by decide +kernel) Page378.sums3784 <|
    .link (by decide +kernel) Page378.sums3785 <|
    .link (by decide +kernel) Page378.sums3786 <|
    .link (by decide +kernel) Page378.sums3787 <|
    .link (by decide +kernel) Page378.sums3788 <|
    .link (by decide +kernel) Page378.sums3789 <| .nil 3790,
    by decide +kernel⟩

noncomputable def list382 : List Wide := [Page382.cells3820,Page382.cells3821,Page382.cells3822,Page382.cells3823,Page382.cells3824,Page382.cells3825,Page382.cells3826,Page382.cells3827,Page382.cells3828,Page382.cells3829]

noncomputable def total382 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11024505916)),(.ofNat (nat_lit 11024537926)),true⟩,⟨(.ofNat (nat_lit 29657293389)),(.ofNat (nat_lit 29657325401)),true⟩,⟨(.ofNat (nat_lit 147046075742694)),(.ofNat (nat_lit 147046075774706)),true⟩,⟨(.ofNat (nat_lit 53781195580638)),(.ofNat (nat_lit 53781195612650)),true⟩,⟨(.ofNat (nat_lit 11658932181160)),(.ofNat (nat_lit 11658932213172)),true⟩,⟨(.ofNat (nat_lit 20635264294123)),(.ofNat (nat_lit 20635264326133)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1581440148509220)),(.ofNat (nat_lit 1581440149565239)),true⟩,⟨(.ofNat (nat_lit 577576787583010)),(.ofNat (nat_lit 577576788043176)),true⟩,⟨(.ofNat (nat_lit 125999073778942)),(.ofNat (nat_lit 125999073915777)),true⟩,⟨(.ofNat (nat_lit 217545336718218)),(.ofNat (nat_lit 217545336919836)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 234859954)),(.ofNat (nat_lit 234891964)),true⟩,⟨(.ofNat (nat_lit 566690121)),(.ofNat (nat_lit 566722131)),true⟩,⟨(.ofNat (nat_lit 627484058838)),(.ofNat (nat_lit 627484090848)),true⟩,⟨(.ofNat (nat_lit 294542388747)),(.ofNat (nat_lit 294542420758)),true⟩,⟨(.ofNat (nat_lit 61445170720)),(.ofNat (nat_lit 61445202730)),true⟩,⟨(.ofNat (nat_lit 127653367319)),(.ofNat (nat_lit 127653399330)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6176822811470)),(.ofNat (nat_lit 6176822847767)),true⟩,⟨(.ofNat (nat_lit 2755814739635)),(.ofNat (nat_lit 2755814773581)),true⟩,⟨(.ofNat (nat_lit 555868238951)),(.ofNat (nat_lit 555868271350)),true⟩,⟨(.ofNat (nat_lit 1128534410910)),(.ofNat (nat_lit 1128534443709)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 134521130335055073806)),(.ofNat (nat_lit 134521130335055076526)),true⟩⟩

theorem page382 : Span 3820 3830 list382 total382 :=
  ⟨.link (by decide +kernel) Page382.sums3820 <|
    .link (by decide +kernel) Page382.sums3821 <|
    .link (by decide +kernel) Page382.sums3822 <|
    .link (by decide +kernel) Page382.sums3823 <|
    .link (by decide +kernel) Page382.sums3824 <|
    .link (by decide +kernel) Page382.sums3825 <|
    .link (by decide +kernel) Page382.sums3826 <|
    .link (by decide +kernel) Page382.sums3827 <|
    .link (by decide +kernel) Page382.sums3828 <|
    .link (by decide +kernel) Page382.sums3829 <| .nil 3830,
    by decide +kernel⟩

noncomputable def list386 : List Wide := [Page386.cells3860,Page386.cells3861,Page386.cells3862,Page386.cells3863,Page386.cells3864,Page386.cells3865,Page386.cells3866,Page386.cells3867,Page386.cells3868,Page386.cells3869]

noncomputable def total386 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10026559542)),(.ofNat (nat_lit 10026591555)),true⟩,⟨(.ofNat (nat_lit 27064957914)),(.ofNat (nat_lit 27064989926)),true⟩,⟨(.ofNat (nat_lit 152980406245624)),(.ofNat (nat_lit 152980406277635)),true⟩,⟨(.ofNat (nat_lit 55780748451821)),(.ofNat (nat_lit 55780748483832)),true⟩,⟨(.ofNat (nat_lit 12089628208630)),(.ofNat (nat_lit 12089628240641)),true⟩,⟨(.ofNat (nat_lit 21230173809881)),(.ofNat (nat_lit 21230173841894)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1666691188684562)),(.ofNat (nat_lit 1666691189808921)),true⟩,⟨(.ofNat (nat_lit 606864430666197)),(.ofNat (nat_lit 606864431152057)),true⟩,⟨(.ofNat (nat_lit 132282187943788)),(.ofNat (nat_lit 132282188086568)),true⟩,⟨(.ofNat (nat_lit 227215690358835)),(.ofNat (nat_lit 227215690569531)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 271632902)),(.ofNat (nat_lit 271664913)),true⟩,⟨(.ofNat (nat_lit 657800193)),(.ofNat (nat_lit 657832203)),true⟩,⟨(.ofNat (nat_lit 1079568115236)),(.ofNat (nat_lit 1079568147247)),true⟩,⟨(.ofNat (nat_lit 487693705699)),(.ofNat (nat_lit 487693737711)),true⟩,⟨(.ofNat (nat_lit 102369342079)),(.ofNat (nat_lit 102369374090)),true⟩,⟨(.ofNat (nat_lit 199585874735)),(.ofNat (nat_lit 199585906746)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11151558620406)),(.ofNat (nat_lit 11151558660662)),true⟩,⟨(.ofNat (nat_lit 4799555732341)),(.ofNat (nat_lit 4799555767920)),true⟩,⟨(.ofNat (nat_lit 971786069416)),(.ofNat (nat_lit 971786102142)),true⟩,⟨(.ofNat (nat_lit 1857161716635)),(.ofNat (nat_lit 1857161750010)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 123417492675866596496)),(.ofNat (nat_lit 123417492675866599216)),true⟩⟩

theorem page386 : Span 3860 3870 list386 total386 :=
  ⟨.link (by decide +kernel) Page386.sums3860 <|
    .link (by decide +kernel) Page386.sums3861 <|
    .link (by decide +kernel) Page386.sums3862 <|
    .link (by decide +kernel) Page386.sums3863 <|
    .link (by decide +kernel) Page386.sums3864 <|
    .link (by decide +kernel) Page386.sums3865 <|
    .link (by decide +kernel) Page386.sums3866 <|
    .link (by decide +kernel) Page386.sums3867 <|
    .link (by decide +kernel) Page386.sums3868 <|
    .link (by decide +kernel) Page386.sums3869 <| .nil 3870,
    by decide +kernel⟩

noncomputable def list390 : List Wide := [Page390.cells3900,Page390.cells3901,Page390.cells3902,Page390.cells3903,Page390.cells3904,Page390.cells3905,Page390.cells3906,Page390.cells3907,Page390.cells3908,Page390.cells3909]

noncomputable def total390 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10042010626)),(.ofNat (nat_lit 10042042637)),true⟩,⟨(.ofNat (nat_lit 27343030021)),(.ofNat (nat_lit 27343062032)),true⟩,⟨(.ofNat (nat_lit 164247235991413)),(.ofNat (nat_lit 164247236023424)),true⟩,⟨(.ofNat (nat_lit 59612608635779)),(.ofNat (nat_lit 59612608667789)),true⟩,⟨(.ofNat (nat_lit 12796190564459)),(.ofNat (nat_lit 12796190596469)),true⟩,⟨(.ofNat (nat_lit 22730255831679)),(.ofNat (nat_lit 22730255863692)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1852345872205782)),(.ofNat (nat_lit 1852345873481438)),true⟩,⟨(.ofNat (nat_lit 672229875415281)),(.ofNat (nat_lit 672229875960356)),true⟩,⟨(.ofNat (nat_lit 145488622571646)),(.ofNat (nat_lit 145488622727768)),true⟩,⟨(.ofNat (nat_lit 251956070656918)),(.ofNat (nat_lit 251956070890909)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 442017068)),(.ofNat (nat_lit 442049079)),true⟩,⟨(.ofNat (nat_lit 1064962896)),(.ofNat (nat_lit 1064994906)),true⟩,⟨(.ofNat (nat_lit 1120930731807)),(.ofNat (nat_lit 1120930763817)),true⟩,⟨(.ofNat (nat_lit 503591587905)),(.ofNat (nat_lit 503591619915)),true⟩,⟨(.ofNat (nat_lit 99143382642)),(.ofNat (nat_lit 99143414652)),true⟩,⟨(.ofNat (nat_lit 216650860233)),(.ofNat (nat_lit 216650892243)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10816180483040)),(.ofNat (nat_lit 10816180524638)),true⟩,⟨(.ofNat (nat_lit 4600736416610)),(.ofNat (nat_lit 4600736452679)),true⟩,⟨(.ofNat (nat_lit 867062561791)),(.ofNat (nat_lit 867062594558)),true⟩,⟨(.ofNat (nat_lit 1859266648896)),(.ofNat (nat_lit 1859266682530)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 112152850091422468588)),(.ofNat (nat_lit 112152850091422471308)),true⟩⟩

theorem page390 : Span 3900 3910 list390 total390 :=
  ⟨.link (by decide +kernel) Page390.sums3900 <|
    .link (by decide +kernel) Page390.sums3901 <|
    .link (by decide +kernel) Page390.sums3902 <|
    .link (by decide +kernel) Page390.sums3903 <|
    .link (by decide +kernel) Page390.sums3904 <|
    .link (by decide +kernel) Page390.sums3905 <|
    .link (by decide +kernel) Page390.sums3906 <|
    .link (by decide +kernel) Page390.sums3907 <|
    .link (by decide +kernel) Page390.sums3908 <|
    .link (by decide +kernel) Page390.sums3909 <| .nil 3910,
    by decide +kernel⟩

noncomputable def list394 : List Wide := [Page394.cells3940,Page394.cells3941,Page394.cells3942,Page394.cells3943,Page394.cells3944,Page394.cells3945,Page394.cells3946,Page394.cells3947,Page394.cells3948,Page394.cells3949]

noncomputable def total394 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10042581124)),(.ofNat (nat_lit 10042613135)),true⟩,⟨(.ofNat (nat_lit 27397429863)),(.ofNat (nat_lit 27397461876)),true⟩,⟨(.ofNat (nat_lit 172028593839395)),(.ofNat (nat_lit 172028593871408)),true⟩,⟨(.ofNat (nat_lit 62445849979797)),(.ofNat (nat_lit 62445850011808)),true⟩,⟨(.ofNat (nat_lit 13378088775486)),(.ofNat (nat_lit 13378088807497)),true⟩,⟨(.ofNat (nat_lit 23712840977814)),(.ofNat (nat_lit 23712841009826)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1932820827480756)),(.ofNat (nat_lit 1932820828816837)),true⟩,⟨(.ofNat (nat_lit 700926436432349)),(.ofNat (nat_lit 700926437001082)),true⟩,⟨(.ofNat (nat_lit 151450765173318)),(.ofNat (nat_lit 151450765334940)),true⟩,⟨(.ofNat (nat_lit 261785406194569)),(.ofNat (nat_lit 261785406436910)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 574637020)),(.ofNat (nat_lit 574669030)),true⟩,⟨(.ofNat (nat_lit 1387638252)),(.ofNat (nat_lit 1387670262)),true⟩,⟨(.ofNat (nat_lit 1870786469309)),(.ofNat (nat_lit 1870786501320)),true⟩,⟨(.ofNat (nat_lit 808821714579)),(.ofNat (nat_lit 808821746590)),true⟩,⟨(.ofNat (nat_lit 157198746179)),(.ofNat (nat_lit 157198778189)),true⟩,⟨(.ofNat (nat_lit 325909206784)),(.ofNat (nat_lit 325909238796)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18490750400074)),(.ofNat (nat_lit 18490750449306)),true⟩,⟨(.ofNat (nat_lit 7565296544618)),(.ofNat (nat_lit 7565296583588)),true⟩,⟨(.ofNat (nat_lit 1397450487465)),(.ofNat (nat_lit 1397450520735)),true⟩,⟨(.ofNat (nat_lit 2856118482978)),(.ofNat (nat_lit 2856118517554)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 109352179077310609989)),(.ofNat (nat_lit 109352179077310612709)),true⟩⟩

theorem page394 : Span 3940 3950 list394 total394 :=
  ⟨.link (by decide +kernel) Page394.sums3940 <|
    .link (by decide +kernel) Page394.sums3941 <|
    .link (by decide +kernel) Page394.sums3942 <|
    .link (by decide +kernel) Page394.sums3943 <|
    .link (by decide +kernel) Page394.sums3944 <|
    .link (by decide +kernel) Page394.sums3945 <|
    .link (by decide +kernel) Page394.sums3946 <|
    .link (by decide +kernel) Page394.sums3947 <|
    .link (by decide +kernel) Page394.sums3948 <|
    .link (by decide +kernel) Page394.sums3949 <| .nil 3950,
    by decide +kernel⟩

noncomputable def list398 : List Wide := [Page398.cells3980,Page398.cells3981,Page398.cells3982,Page398.cells3983,Page398.cells3984,Page398.cells3985,Page398.cells3986,Page398.cells3987,Page398.cells3988,Page398.cells3989]

noncomputable def total398 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9260380993)),(.ofNat (nat_lit 9260413004)),true⟩,⟨(.ofNat (nat_lit 25364926125)),(.ofNat (nat_lit 25364958137)),true⟩,⟨(.ofNat (nat_lit 196860682943971)),(.ofNat (nat_lit 196860682975982)),true⟩,⟨(.ofNat (nat_lit 70992476529906)),(.ofNat (nat_lit 70992476561917)),true⟩,⟨(.ofNat (nat_lit 15240492933373)),(.ofNat (nat_lit 15240492965384)),true⟩,⟨(.ofNat (nat_lit 26689478913046)),(.ofNat (nat_lit 26689478945056)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2326620710873385)),(.ofNat (nat_lit 2326620712527620)),true⟩,⟨(.ofNat (nat_lit 838575784192990)),(.ofNat (nat_lit 838575784882631)),true⟩,⟨(.ofNat (nat_lit 181233440464334)),(.ofNat (nat_lit 181233440653995)),true⟩,⟨(.ofNat (nat_lit 310802738009057)),(.ofNat (nat_lit 310802738296367)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 796331923)),(.ofNat (nat_lit 796363933)),true⟩,⟨(.ofNat (nat_lit 1921311387)),(.ofNat (nat_lit 1921343397)),true⟩,⟨(.ofNat (nat_lit 3204935830737)),(.ofNat (nat_lit 3204935862747)),true⟩,⟨(.ofNat (nat_lit 1326589477192)),(.ofNat (nat_lit 1326589509202)),true⟩,⟨(.ofNat (nat_lit 262698655172)),(.ofNat (nat_lit 262698687182)),true⟩,⟨(.ofNat (nat_lit 509909834859)),(.ofNat (nat_lit 509909866869)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 32963640746254)),(.ofNat (nat_lit 32963640810601)),true⟩,⟨(.ofNat (nat_lit 12925286596446)),(.ofNat (nat_lit 12925286640946)),true⟩,⟨(.ofNat (nat_lit 2416394585917)),(.ofNat (nat_lit 2416394620197)),true⟩,⟨(.ofNat (nat_lit 4646261142942)),(.ofNat (nat_lit 4646261179318)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 92901362812252975210)),(.ofNat (nat_lit 92901362812252977931)),true⟩⟩

theorem page398 : Span 3980 3990 list398 total398 :=
  ⟨.link (by decide +kernel) Page398.sums3980 <|
    .link (by decide +kernel) Page398.sums3981 <|
    .link (by decide +kernel) Page398.sums3982 <|
    .link (by decide +kernel) Page398.sums3983 <|
    .link (by decide +kernel) Page398.sums3984 <|
    .link (by decide +kernel) Page398.sums3985 <|
    .link (by decide +kernel) Page398.sums3986 <|
    .link (by decide +kernel) Page398.sums3987 <|
    .link (by decide +kernel) Page398.sums3988 <|
    .link (by decide +kernel) Page398.sums3989 <| .nil 3990,
    by decide +kernel⟩

noncomputable def list402 : List Wide := [Page402.cells4020,Page402.cells4021,Page402.cells4022,Page402.cells4023,Page402.cells4024,Page402.cells4025,Page402.cells4026,Page402.cells4027,Page402.cells4028,Page402.cells4029]

noncomputable def total402 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8448766859)),(.ofNat (nat_lit 8448798871)),true⟩,⟨(.ofNat (nat_lit 23203153014)),(.ofNat (nat_lit 23203185024)),true⟩,⟨(.ofNat (nat_lit 193976673995860)),(.ofNat (nat_lit 193976674027870)),true⟩,⟨(.ofNat (nat_lit 69895253638735)),(.ofNat (nat_lit 69895253670746)),true⟩,⟨(.ofNat (nat_lit 14989260885210)),(.ofNat (nat_lit 14989260917222)),true⟩,⟨(.ofNat (nat_lit 26177038117858)),(.ofNat (nat_lit 26177038149868)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2291834574341052)),(.ofNat (nat_lit 2291834575976406)),true⟩,⟨(.ofNat (nat_lit 825406982025488)),(.ofNat (nat_lit 825406982706457)),true⟩,⟨(.ofNat (nat_lit 178239057302175)),(.ofNat (nat_lit 178239057489577)),true⟩,⟨(.ofNat (nat_lit 305171787848694)),(.ofNat (nat_lit 305171788132004)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 822630903)),(.ofNat (nat_lit 822662913)),true⟩,⟨(.ofNat (nat_lit 1985934738)),(.ofNat (nat_lit 1985966750)),true⟩,⟨(.ofNat (nat_lit 3692715291467)),(.ofNat (nat_lit 3692715323477)),true⟩,⟨(.ofNat (nat_lit 1490723070666)),(.ofNat (nat_lit 1490723102677)),true⟩,⟨(.ofNat (nat_lit 293805551957)),(.ofNat (nat_lit 293805583967)),true⟩,⟨(.ofNat (nat_lit 548765556843)),(.ofNat (nat_lit 548765588853)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 37665813435301)),(.ofNat (nat_lit 37665813504299)),true⟩,⟨(.ofNat (nat_lit 14426268239246)),(.ofNat (nat_lit 14426268285200)),true⟩,⟨(.ofNat (nat_lit 2670907564767)),(.ofNat (nat_lit 2670907599271)),true⟩,⟨(.ofNat (nat_lit 4969274522841)),(.ofNat (nat_lit 4969274559503)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 81577040227047881449)),(.ofNat (nat_lit 81577040227047884171)),true⟩⟩

theorem page402 : Span 4020 4030 list402 total402 :=
  ⟨.link (by decide +kernel) Page402.sums4020 <|
    .link (by decide +kernel) Page402.sums4021 <|
    .link (by decide +kernel) Page402.sums4022 <|
    .link (by decide +kernel) Page402.sums4023 <|
    .link (by decide +kernel) Page402.sums4024 <|
    .link (by decide +kernel) Page402.sums4025 <|
    .link (by decide +kernel) Page402.sums4026 <|
    .link (by decide +kernel) Page402.sums4027 <|
    .link (by decide +kernel) Page402.sums4028 <|
    .link (by decide +kernel) Page402.sums4029 <| .nil 4030,
    by decide +kernel⟩

noncomputable def list406 : List Wide := [Page406.cells4060,Page406.cells4061,Page406.cells4062,Page406.cells4063,Page406.cells4064,Page406.cells4065,Page406.cells4066,Page406.cells4067,Page406.cells4068,Page406.cells4069]

noncomputable def total406 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17814379957)),(.ofNat (nat_lit 17814411968)),true⟩,⟨(.ofNat (nat_lit 50077097070)),(.ofNat (nat_lit 50077129080)),true⟩,⟨(.ofNat (nat_lit 898692272324021)),(.ofNat (nat_lit 898692272356032)),true⟩,⟨(.ofNat (nat_lit 320455990600714)),(.ofNat (nat_lit 320455990632724)),true⟩,⟨(.ofNat (nat_lit 68649689160680)),(.ofNat (nat_lit 68649689192694)),true⟩,⟨(.ofNat (nat_lit 118586149027239)),(.ofNat (nat_lit 118586149059250)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13276504845488915)),(.ofNat (nat_lit 13276504856074908)),true⟩,⟨(.ofNat (nat_lit 4718116353540897)),(.ofNat (nat_lit 4718116357653351)),true⟩,⟨(.ofNat (nat_lit 1014359635868419)),(.ofNat (nat_lit 1014359636848150)),true⟩,⟨(.ofNat (nat_lit 1722725822066055)),(.ofNat (nat_lit 1722725823640798)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4170487889)),(.ofNat (nat_lit 4170519902)),true⟩,⟨(.ofNat (nat_lit 10074154898)),(.ofNat (nat_lit 10074186908)),true⟩,⟨(.ofNat (nat_lit 32735908823494)),(.ofNat (nat_lit 32735908855505)),true⟩,⟨(.ofNat (nat_lit 12982822048764)),(.ofNat (nat_lit 12982822080776)),true⟩,⟨(.ofNat (nat_lit 2506045203934)),(.ofNat (nat_lit 2506045235946)),true⟩,⟨(.ofNat (nat_lit 4572168233345)),(.ofNat (nat_lit 4572168265355)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 377427070955352)),(.ofNat (nat_lit 377427071410668)),true⟩,⟨(.ofNat (nat_lit 142211830561132)),(.ofNat (nat_lit 142211830750489)),true⟩,⟨(.ofNat (nat_lit 25695273562395)),(.ofNat (nat_lit 25695273621932)),true⟩,⟨(.ofNat (nat_lit 47075380234840)),(.ofNat (nat_lit 47075380317560)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 88616181266235149191)),(.ofNat (nat_lit 88616181266235151911)),true⟩⟩

theorem page406 : Span 4060 4070 list406 total406 :=
  ⟨.link (by decide +kernel) Page406.sums4060 <|
    .link (by decide +kernel) Page406.sums4061 <|
    .link (by decide +kernel) Page406.sums4062 <|
    .link (by decide +kernel) Page406.sums4063 <|
    .link (by decide +kernel) Page406.sums4064 <|
    .link (by decide +kernel) Page406.sums4065 <|
    .link (by decide +kernel) Page406.sums4066 <|
    .link (by decide +kernel) Page406.sums4067 <|
    .link (by decide +kernel) Page406.sums4068 <|
    .link (by decide +kernel) Page406.sums4069 <| .nil 4070,
    by decide +kernel⟩

noncomputable def list410 : List Wide := [Page410.cells4100,Page410.cells4101,Page410.cells4102,Page410.cells4103,Page410.cells4104,Page410.cells4105,Page410.cells4106,Page410.cells4107,Page410.cells4108,Page410.cells4109]

noncomputable def total410 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8631214839)),(.ofNat (nat_lit 8631246849)),true⟩,⟨(.ofNat (nat_lit 23789585124)),(.ofNat (nat_lit 23789617134)),true⟩,⟨(.ofNat (nat_lit 262820918775130)),(.ofNat (nat_lit 262820918807140)),true⟩,⟨(.ofNat (nat_lit 92873066203174)),(.ofNat (nat_lit 92873066235184)),true⟩,⟨(.ofNat (nat_lit 20396980131306)),(.ofNat (nat_lit 20396980163317)),true⟩,⟨(.ofNat (nat_lit 34425195825794)),(.ofNat (nat_lit 34425195857806)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3200199804719062)),(.ofNat (nat_lit 3200199806996456)),true⟩,⟨(.ofNat (nat_lit 1138578863341773)),(.ofNat (nat_lit 1138578864273307)),true⟩,⟨(.ofNat (nat_lit 249934068135706)),(.ofNat (nat_lit 249934068385544)),true⟩,⟨(.ofNat (nat_lit 418840712657244)),(.ofNat (nat_lit 418840713037543)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2018413172)),(.ofNat (nat_lit 2018445183)),true⟩,⟨(.ofNat (nat_lit 4860127293)),(.ofNat (nat_lit 4860159303)),true⟩,⟨(.ofNat (nat_lit 7449064102840)),(.ofNat (nat_lit 7449064134850)),true⟩,⟨(.ofNat (nat_lit 2699743837194)),(.ofNat (nat_lit 2699743869205)),true⟩,⟨(.ofNat (nat_lit 690641631152)),(.ofNat (nat_lit 690641663162)),true⟩,⟨(.ofNat (nat_lit 1083572578108)),(.ofNat (nat_lit 1083572610118)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 72816708655294)),(.ofNat (nat_lit 72816708764712)),true⟩,⟨(.ofNat (nat_lit 24896595922918)),(.ofNat (nat_lit 24896595980670)),true⟩,⟨(.ofNat (nat_lit 6107238383074)),(.ofNat (nat_lit 6107238421309)),true⟩,⟨(.ofNat (nat_lit 9371607097191)),(.ofNat (nat_lit 9371607138783)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 68890255282596661718)),(.ofNat (nat_lit 68890255282596664438)),true⟩⟩

theorem page410 : Span 4100 4110 list410 total410 :=
  ⟨.link (by decide +kernel) Page410.sums4100 <|
    .link (by decide +kernel) Page410.sums4101 <|
    .link (by decide +kernel) Page410.sums4102 <|
    .link (by decide +kernel) Page410.sums4103 <|
    .link (by decide +kernel) Page410.sums4104 <|
    .link (by decide +kernel) Page410.sums4105 <|
    .link (by decide +kernel) Page410.sums4106 <|
    .link (by decide +kernel) Page410.sums4107 <|
    .link (by decide +kernel) Page410.sums4108 <|
    .link (by decide +kernel) Page410.sums4109 <| .nil 4110,
    by decide +kernel⟩

noncomputable def list414 : List Wide := [Page414.cells4140,Page414.cells4141,Page414.cells4142,Page414.cells4143,Page414.cells4144,Page414.cells4145,Page414.cells4146,Page414.cells4147,Page414.cells4148,Page414.cells4149]

noncomputable def total414 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10911989030)),(.ofNat (nat_lit 10912021041)),true⟩,⟨(.ofNat (nat_lit 30397414623)),(.ofNat (nat_lit 30397446633)),true⟩,⟨(.ofNat (nat_lit 386320749002953)),(.ofNat (nat_lit 386320749034963)),true⟩,⟨(.ofNat (nat_lit 136975389800015)),(.ofNat (nat_lit 136975389832026)),true⟩,⟨(.ofNat (nat_lit 29745866976047)),(.ofNat (nat_lit 29745867008058)),true⟩,⟨(.ofNat (nat_lit 50797642233725)),(.ofNat (nat_lit 50797642265737)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5101678137519540)),(.ofNat (nat_lit 5101678141355325)),true⟩,⟨(.ofNat (nat_lit 1812284833731912)),(.ofNat (nat_lit 1812284835258304)),true⟩,⟨(.ofNat (nat_lit 393869744407464)),(.ofNat (nat_lit 393869744794231)),true⟩,⟨(.ofNat (nat_lit 664495370215786)),(.ofNat (nat_lit 664495370819219)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3489081030)),(.ofNat (nat_lit 3489113042)),true⟩,⟨(.ofNat (nat_lit 8404788481)),(.ofNat (nat_lit 8404820493)),true⟩,⟨(.ofNat (nat_lit 16715157391172)),(.ofNat (nat_lit 16715157423183)),true⟩,⟨(.ofNat (nat_lit 5849776620443)),(.ofNat (nat_lit 5849776652457)),true⟩,⟨(.ofNat (nat_lit 1363147395116)),(.ofNat (nat_lit 1363147427128)),true⟩,⟨(.ofNat (nat_lit 2154499216362)),(.ofNat (nat_lit 2154499248372)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 172686134804952)),(.ofNat (nat_lit 172686135041236)),true⟩,⟨(.ofNat (nat_lit 56413477850351)),(.ofNat (nat_lit 56413477946340)),true⟩,⟨(.ofNat (nat_lit 12426238694671)),(.ofNat (nat_lit 12426238740358)),true⟩,⟨(.ofNat (nat_lit 19294704887538)),(.ofNat (nat_lit 19294704940637)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73866921884112697075)),(.ofNat (nat_lit 73866921884112699795)),true⟩⟩

theorem page414 : Span 4140 4150 list414 total414 :=
  ⟨.link (by decide +kernel) Page414.sums4140 <|
    .link (by decide +kernel) Page414.sums4141 <|
    .link (by decide +kernel) Page414.sums4142 <|
    .link (by decide +kernel) Page414.sums4143 <|
    .link (by decide +kernel) Page414.sums4144 <|
    .link (by decide +kernel) Page414.sums4145 <|
    .link (by decide +kernel) Page414.sums4146 <|
    .link (by decide +kernel) Page414.sums4147 <|
    .link (by decide +kernel) Page414.sums4148 <|
    .link (by decide +kernel) Page414.sums4149 <| .nil 4150,
    by decide +kernel⟩

noncomputable def list418 : List Wide := [Page418.cells4180,Page418.cells4181,Page418.cells4182,Page418.cells4183,Page418.cells4184,Page418.cells4185,Page418.cells4186,Page418.cells4187,Page418.cells4188,Page418.cells4189]

noncomputable def total418 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9264087827)),(.ofNat (nat_lit 9264119839)),true⟩,⟨(.ofNat (nat_lit 25739098675)),(.ofNat (nat_lit 25739130685)),true⟩,⟨(.ofNat (nat_lit 288201574804963)),(.ofNat (nat_lit 288201574836974)),true⟩,⟨(.ofNat (nat_lit 101903597270087)),(.ofNat (nat_lit 101903597302098)),true⟩,⟨(.ofNat (nat_lit 22214110215391)),(.ofNat (nat_lit 22214110247402)),true⟩,⟨(.ofNat (nat_lit 37771254037557)),(.ofNat (nat_lit 37771254069569)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3625122285393531)),(.ofNat (nat_lit 3625122288043600)),true⟩,⟨(.ofNat (nat_lit 1287770982692593)),(.ofNat (nat_lit 1287770983762164)),true⟩,⟨(.ofNat (nat_lit 280872429138876)),(.ofNat (nat_lit 280872429419501)),true⟩,⟨(.ofNat (nat_lit 472730130342139)),(.ofNat (nat_lit 472730130772983)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2756378686)),(.ofNat (nat_lit 2756410698)),true⟩,⟨(.ofNat (nat_lit 6635088568)),(.ofNat (nat_lit 6635120579)),true⟩,⟨(.ofNat (nat_lit 11002380820374)),(.ofNat (nat_lit 11002380852384)),true⟩,⟨(.ofNat (nat_lit 3676958334487)),(.ofNat (nat_lit 3676958366497)),true⟩,⟨(.ofNat (nat_lit 904463643408)),(.ofNat (nat_lit 904463675418)),true⟩,⟨(.ofNat (nat_lit 1367727740248)),(.ofNat (nat_lit 1367727772258)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 108604048101653)),(.ofNat (nat_lit 108604048255646)),true⟩,⟨(.ofNat (nat_lit 33846383642151)),(.ofNat (nat_lit 33846383710321)),true⟩,⟨(.ofNat (nat_lit 7863130533739)),(.ofNat (nat_lit 7863130573862)),true⟩,⟨(.ofNat (nat_lit 11614111614431)),(.ofNat (nat_lit 11614111658340)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 69144603050788960446)),(.ofNat (nat_lit 69144603050788963166)),true⟩⟩

theorem page418 : Span 4180 4190 list418 total418 :=
  ⟨.link (by decide +kernel) Page418.sums4180 <|
    .link (by decide +kernel) Page418.sums4181 <|
    .link (by decide +kernel) Page418.sums4182 <|
    .link (by decide +kernel) Page418.sums4183 <|
    .link (by decide +kernel) Page418.sums4184 <|
    .link (by decide +kernel) Page418.sums4185 <|
    .link (by decide +kernel) Page418.sums4186 <|
    .link (by decide +kernel) Page418.sums4187 <|
    .link (by decide +kernel) Page418.sums4188 <|
    .link (by decide +kernel) Page418.sums4189 <| .nil 4190,
    by decide +kernel⟩

noncomputable def list422 : List Wide := [Page422.cells4220,Page422.cells4221,Page422.cells4222,Page422.cells4223,Page422.cells4224,Page422.cells4225,Page422.cells4226,Page422.cells4227,Page422.cells4228,Page422.cells4229]

noncomputable def total422 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11124107636)),(.ofNat (nat_lit 11124139646)),true⟩,⟨(.ofNat (nat_lit 31006601682)),(.ofNat (nat_lit 31006633692)),true⟩,⟨(.ofNat (nat_lit 395333776493141)),(.ofNat (nat_lit 395333776525152)),true⟩,⟨(.ofNat (nat_lit 139709397652624)),(.ofNat (nat_lit 139709397684634)),true⟩,⟨(.ofNat (nat_lit 30403820696143)),(.ofNat (nat_lit 30403820728154)),true⟩,⟨(.ofNat (nat_lit 51605034850538)),(.ofNat (nat_lit 51605034882548)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5171203031163743)),(.ofNat (nat_lit 5171203035045931)),true⟩,⟨(.ofNat (nat_lit 1833248322582338)),(.ofNat (nat_lit 1833248324124900)),true⟩,⟨(.ofNat (nat_lit 398872265584659)),(.ofNat (nat_lit 398872265975766)),true⟩,⟨(.ofNat (nat_lit 670535675259214)),(.ofNat (nat_lit 670535675867826)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2937711577)),(.ofNat (nat_lit 2937743588)),true⟩,⟨(.ofNat (nat_lit 7079841126)),(.ofNat (nat_lit 7079873136)),true⟩,⟨(.ofNat (nat_lit 15111916531180)),(.ofNat (nat_lit 15111916563190)),true⟩,⟨(.ofNat (nat_lit 4912844877814)),(.ofNat (nat_lit 4912844909826)),true⟩,⟨(.ofNat (nat_lit 1192153020525)),(.ofNat (nat_lit 1192153052536)),true⟩,⟨(.ofNat (nat_lit 1717938297868)),(.ofNat (nat_lit 1717938329879)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 155024909142483)),(.ofNat (nat_lit 155024909358513)),true⟩,⟨(.ofNat (nat_lit 46908210365649)),(.ofNat (nat_lit 46908210450613)),true⟩,⟨(.ofNat (nat_lit 10670190223187)),(.ofNat (nat_lit 10670190266760)),true⟩,⟨(.ofNat (nat_lit 15102695629597)),(.ofNat (nat_lit 15102695677839)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74394476144952023940)),(.ofNat (nat_lit 74394476144952026661)),true⟩⟩

theorem page422 : Span 4220 4230 list422 total422 :=
  ⟨.link (by decide +kernel) Page422.sums4220 <|
    .link (by decide +kernel) Page422.sums4221 <|
    .link (by decide +kernel) Page422.sums4222 <|
    .link (by decide +kernel) Page422.sums4223 <|
    .link (by decide +kernel) Page422.sums4224 <|
    .link (by decide +kernel) Page422.sums4225 <|
    .link (by decide +kernel) Page422.sums4226 <|
    .link (by decide +kernel) Page422.sums4227 <|
    .link (by decide +kernel) Page422.sums4228 <|
    .link (by decide +kernel) Page422.sums4229 <| .nil 4230,
    by decide +kernel⟩

noncomputable def list426 : List Wide := [Page426.cells4260,Page426.cells4261,Page426.cells4262,Page426.cells4263,Page426.cells4264,Page426.cells4265,Page426.cells4266,Page426.cells4267,Page426.cells4268,Page426.cells4269]

noncomputable def total426 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9411594743)),(.ofNat (nat_lit 9411626754)),true⟩,⟨(.ofNat (nat_lit 26254731891)),(.ofNat (nat_lit 26254763901)),true⟩,⟨(.ofNat (nat_lit 370303990044877)),(.ofNat (nat_lit 370303990076888)),true⟩,⟨(.ofNat (nat_lit 130549327557193)),(.ofNat (nat_lit 130549327589204)),true⟩,⟨(.ofNat (nat_lit 28399268418426)),(.ofNat (nat_lit 28399268450436)),true⟩,⟨(.ofNat (nat_lit 48002439460694)),(.ofNat (nat_lit 48002439492705)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4863755426260436)),(.ofNat (nat_lit 4863755429927431)),true⟩,⟨(.ofNat (nat_lit 1721874932704913)),(.ofNat (nat_lit 1721874934160123)),true⟩,⟨(.ofNat (nat_lit 374506880713891)),(.ofNat (nat_lit 374506881083920)),true⟩,⟨(.ofNat (nat_lit 628293074685572)),(.ofNat (nat_lit 628293075259762)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2390459803)),(.ofNat (nat_lit 2390491813)),true⟩,⟨(.ofNat (nat_lit 5757110743)),(.ofNat (nat_lit 5757142753)),true⟩,⟨(.ofNat (nat_lit 13429308508941)),(.ofNat (nat_lit 13429308540953)),true⟩,⟨(.ofNat (nat_lit 4238533878239)),(.ofNat (nat_lit 4238533910249)),true⟩,⟨(.ofNat (nat_lit 1033858929279)),(.ofNat (nat_lit 1033858961289)),true⟩,⟨(.ofNat (nat_lit 1429696265894)),(.ofNat (nat_lit 1429696297904)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 138784667010144)),(.ofNat (nat_lit 138784667208465)),true⟩,⟨(.ofNat (nat_lit 40839392220342)),(.ofNat (nat_lit 40839392298900)),true⟩,⟨(.ofNat (nat_lit 9293643788714)),(.ofNat (nat_lit 9293643830837)),true⟩,⟨(.ofNat (nat_lit 12671254251481)),(.ofNat (nat_lit 12671254297205)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62874876324814463189)),(.ofNat (nat_lit 62874876324814465909)),true⟩⟩

theorem page426 : Span 4260 4270 list426 total426 :=
  ⟨.link (by decide +kernel) Page426.sums4260 <|
    .link (by decide +kernel) Page426.sums4261 <|
    .link (by decide +kernel) Page426.sums4262 <|
    .link (by decide +kernel) Page426.sums4263 <|
    .link (by decide +kernel) Page426.sums4264 <|
    .link (by decide +kernel) Page426.sums4265 <|
    .link (by decide +kernel) Page426.sums4266 <|
    .link (by decide +kernel) Page426.sums4267 <|
    .link (by decide +kernel) Page426.sums4268 <|
    .link (by decide +kernel) Page426.sums4269 <| .nil 4270,
    by decide +kernel⟩

noncomputable def list430 : List Wide := [Page430.cells4300,Page430.cells4301,Page430.cells4302,Page430.cells4303,Page430.cells4304,Page430.cells4305,Page430.cells4306,Page430.cells4307,Page430.cells4308,Page430.cells4309]

noncomputable def total430 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9704609275)),(.ofNat (nat_lit 9704641285)),true⟩,⟨(.ofNat (nat_lit 27097353930)),(.ofNat (nat_lit 27097385940)),true⟩,⟨(.ofNat (nat_lit 370971043293499)),(.ofNat (nat_lit 370971043325509)),true⟩,⟨(.ofNat (nat_lit 130889455835263)),(.ofNat (nat_lit 130889455867273)),true⟩,⟨(.ofNat (nat_lit 28458912476059)),(.ofNat (nat_lit 28458912508069)),true⟩,⟨(.ofNat (nat_lit 48109032554855)),(.ofNat (nat_lit 48109032586865)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4819809482048660)),(.ofNat (nat_lit 4819809485679227)),true⟩,⟨(.ofNat (nat_lit 1707004203468252)),(.ofNat (nat_lit 1707004204910369)),true⟩,⟨(.ofNat (nat_lit 371126478440317)),(.ofNat (nat_lit 371126478807289)),true⟩,⟨(.ofNat (nat_lit 622631129849754)),(.ofNat (nat_lit 622631130418705)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1954933576)),(.ofNat (nat_lit 1954965587)),true⟩,⟨(.ofNat (nat_lit 4713888329)),(.ofNat (nat_lit 4713920340)),true⟩,⟨(.ofNat (nat_lit 12072615917336)),(.ofNat (nat_lit 12072615949346)),true⟩,⟨(.ofNat (nat_lit 3747263448282)),(.ofNat (nat_lit 3747263480292)),true⟩,⟨(.ofNat (nat_lit 904109455813)),(.ofNat (nat_lit 904109487825)),true⟩,⟨(.ofNat (nat_lit 1216335066326)),(.ofNat (nat_lit 1216335098338)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 125091690328729)),(.ofNat (nat_lit 125091690512280)),true⟩,⟨(.ofNat (nat_lit 36211092444924)),(.ofNat (nat_lit 36211092518676)),true⟩,⟨(.ofNat (nat_lit 8119675803988)),(.ofNat (nat_lit 8119675844896)),true⟩,⟨(.ofNat (nat_lit 10815951869633)),(.ofNat (nat_lit 10815951913455)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 64348024892396650933)),(.ofNat (nat_lit 64348024892396653653)),true⟩⟩

theorem page430 : Span 4300 4310 list430 total430 :=
  ⟨.link (by decide +kernel) Page430.sums4300 <|
    .link (by decide +kernel) Page430.sums4301 <|
    .link (by decide +kernel) Page430.sums4302 <|
    .link (by decide +kernel) Page430.sums4303 <|
    .link (by decide +kernel) Page430.sums4304 <|
    .link (by decide +kernel) Page430.sums4305 <|
    .link (by decide +kernel) Page430.sums4306 <|
    .link (by decide +kernel) Page430.sums4307 <|
    .link (by decide +kernel) Page430.sums4308 <|
    .link (by decide +kernel) Page430.sums4309 <| .nil 4310,
    by decide +kernel⟩

noncomputable def list434 : List Wide := [Page434.cells4340,Page434.cells4341,Page434.cells4342,Page434.cells4343,Page434.cells4344,Page434.cells4345,Page434.cells4346,Page434.cells4347,Page434.cells4348,Page434.cells4349]

noncomputable def total434 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13249212438)),(.ofNat (nat_lit 13249244449)),true⟩,⟨(.ofNat (nat_lit 37488717789)),(.ofNat (nat_lit 37488749801)),true⟩,⟨(.ofNat (nat_lit 780118924533665)),(.ofNat (nat_lit 780118924565675)),true⟩,⟨(.ofNat (nat_lit 274618190193682)),(.ofNat (nat_lit 274618190225694)),true⟩,⟨(.ofNat (nat_lit 59567292236265)),(.ofNat (nat_lit 59567292268275)),true⟩,⟨(.ofNat (nat_lit 100528250262634)),(.ofNat (nat_lit 100528250294645)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11366194226771820)),(.ofNat (nat_lit 11366194235868637)),true⟩,⟨(.ofNat (nat_lit 4006562632186411)),(.ofNat (nat_lit 4006562635695648)),true⟩,⟨(.ofNat (nat_lit 867700109225543)),(.ofNat (nat_lit 867700110070187)),true⟩,⟨(.ofNat (nat_lit 1454029208761168)),(.ofNat (nat_lit 1454029210101875)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4252965618)),(.ofNat (nat_lit 4252997629)),true⟩,⟨(.ofNat (nat_lit 10277040271)),(.ofNat (nat_lit 10277072281)),true⟩,⟨(.ofNat (nat_lit 37491504258443)),(.ofNat (nat_lit 37491504290457)),true⟩,⟨(.ofNat (nat_lit 11521101224000)),(.ofNat (nat_lit 11521101256013)),true⟩,⟨(.ofNat (nat_lit 2740120588099)),(.ofNat (nat_lit 2740120620111)),true⟩,⟨(.ofNat (nat_lit 3606777478832)),(.ofNat (nat_lit 3606777510842)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 410395245967310)),(.ofNat (nat_lit 410395246526815)),true⟩,⟨(.ofNat (nat_lit 117467748187311)),(.ofNat (nat_lit 117467748363502)),true⟩,⟨(.ofNat (nat_lit 25885879425741)),(.ofNat (nat_lit 25885879488015)),true⟩,⟨(.ofNat (nat_lit 33957711050362)),(.ofNat (nat_lit 33957711122031)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 64866648388706114585)),(.ofNat (nat_lit 64866648388706117305)),true⟩⟩

theorem page434 : Span 4340 4350 list434 total434 :=
  ⟨.link (by decide +kernel) Page434.sums4340 <|
    .link (by decide +kernel) Page434.sums4341 <|
    .link (by decide +kernel) Page434.sums4342 <|
    .link (by decide +kernel) Page434.sums4343 <|
    .link (by decide +kernel) Page434.sums4344 <|
    .link (by decide +kernel) Page434.sums4345 <|
    .link (by decide +kernel) Page434.sums4346 <|
    .link (by decide +kernel) Page434.sums4347 <|
    .link (by decide +kernel) Page434.sums4348 <|
    .link (by decide +kernel) Page434.sums4349 <| .nil 4350,
    by decide +kernel⟩

noncomputable def list438 : List Wide := [Page438.cells4380,Page438.cells4381,Page438.cells4382,Page438.cells4383,Page438.cells4384,Page438.cells4385,Page438.cells4386,Page438.cells4387,Page438.cells4388,Page438.cells4389]

noncomputable def total438 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3718355988)),(.ofNat (nat_lit 3718387999)),true⟩,⟨(.ofNat (nat_lit 10850492711)),(.ofNat (nat_lit 10850524722)),true⟩,⟨(.ofNat (nat_lit 124430578265091)),(.ofNat (nat_lit 124430578297102)),true⟩,⟨(.ofNat (nat_lit 45583240423203)),(.ofNat (nat_lit 45583240455215)),true⟩,⟨(.ofNat (nat_lit 9625974058395)),(.ofNat (nat_lit 9625974090407)),true⟩,⟨(.ofNat (nat_lit 17551122239639)),(.ofNat (nat_lit 17551122271652)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1594345079695512)),(.ofNat (nat_lit 1594345080833475)),true⟩,⟨(.ofNat (nat_lit 580495014504974)),(.ofNat (nat_lit 580495014984952)),true⟩,⟨(.ofNat (nat_lit 124033253545149)),(.ofNat (nat_lit 124033253683351)),true⟩,⟨(.ofNat (nat_lit 218591636741647)),(.ofNat (nat_lit 218591636949076)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16648168)),(.ofNat (nat_lit 16680178)),true⟩,⟨(.ofNat (nat_lit 43520021)),(.ofNat (nat_lit 43552031)),true⟩,⟨(.ofNat (nat_lit 140171002669)),(.ofNat (nat_lit 140171034679)),true⟩,⟨(.ofNat (nat_lit 73853476755)),(.ofNat (nat_lit 73853508765)),true⟩,⟨(.ofNat (nat_lit 12172534666)),(.ofNat (nat_lit 12172566676)),true⟩,⟨(.ofNat (nat_lit 33993287432)),(.ofNat (nat_lit 33993319442)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1670355590710)),(.ofNat (nat_lit 1670355623823)),true⟩,⟨(.ofNat (nat_lit 845952022593)),(.ofNat (nat_lit 845952055173)),true⟩,⟨(.ofNat (nat_lit 135546828303)),(.ofNat (nat_lit 135546860406)),true⟩,⟨(.ofNat (nat_lit 374032333039)),(.ofNat (nat_lit 374032365302)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 169443600089584543994)),(.ofNat (nat_lit 169443600089584546715)),true⟩⟩

theorem page438 : Span 4380 4390 list438 total438 :=
  ⟨.link (by decide +kernel) Page438.sums4380 <|
    .link (by decide +kernel) Page438.sums4381 <|
    .link (by decide +kernel) Page438.sums4382 <|
    .link (by decide +kernel) Page438.sums4383 <|
    .link (by decide +kernel) Page438.sums4384 <|
    .link (by decide +kernel) Page438.sums4385 <|
    .link (by decide +kernel) Page438.sums4386 <|
    .link (by decide +kernel) Page438.sums4387 <|
    .link (by decide +kernel) Page438.sums4388 <|
    .link (by decide +kernel) Page438.sums4389 <| .nil 4390,
    by decide +kernel⟩

noncomputable def list442 : List Wide := [Page442.cells4420,Page442.cells4421,Page442.cells4422,Page442.cells4423,Page442.cells4424,Page442.cells4425,Page442.cells4426,Page442.cells4427,Page442.cells4428,Page442.cells4429]

noncomputable def total442 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3995888302)),(.ofNat (nat_lit 3995920314)),true⟩,⟨(.ofNat (nat_lit 11552623658)),(.ofNat (nat_lit 11552655669)),true⟩,⟨(.ofNat (nat_lit 119426724742328)),(.ofNat (nat_lit 119426724774339)),true⟩,⟨(.ofNat (nat_lit 43536306123203)),(.ofNat (nat_lit 43536306155214)),true⟩,⟨(.ofNat (nat_lit 9411950305423)),(.ofNat (nat_lit 9411950337434)),true⟩,⟨(.ofNat (nat_lit 16678664692498)),(.ofNat (nat_lit 16678664724511)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1452476313644494)),(.ofNat (nat_lit 1452476314648325)),true⟩,⟨(.ofNat (nat_lit 528047853740206)),(.ofNat (nat_lit 528047854169609)),true⟩,⟨(.ofNat (nat_lit 114799167765309)),(.ofNat (nat_lit 114799167893187)),true⟩,⟨(.ofNat (nat_lit 198539821051067)),(.ofNat (nat_lit 198539821239311)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12746627)),(.ofNat (nat_lit 12778637)),true⟩,⟨(.ofNat (nat_lit 33285269)),(.ofNat (nat_lit 33317279)),true⟩,⟨(.ofNat (nat_lit 126828343780)),(.ofNat (nat_lit 126828375790)),true⟩,⟨(.ofNat (nat_lit 64066699722)),(.ofNat (nat_lit 64066731732)),true⟩,⟨(.ofNat (nat_lit 12662286976)),(.ofNat (nat_lit 12662318986)),true⟩,⟨(.ofNat (nat_lit 29182868170)),(.ofNat (nat_lit 29182900180)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1551759544328)),(.ofNat (nat_lit 1551759577373)),true⟩,⟨(.ofNat (nat_lit 753517688823)),(.ofNat (nat_lit 753517721348)),true⟩,⟨(.ofNat (nat_lit 146024683144)),(.ofNat (nat_lit 146024715253)),true⟩,⟨(.ofNat (nat_lit 329957784403)),(.ofNat (nat_lit 329957816641)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 177147740587281696605)),(.ofNat (nat_lit 177147740587281699325)),true⟩⟩

theorem page442 : Span 4420 4430 list442 total442 :=
  ⟨.link (by decide +kernel) Page442.sums4420 <|
    .link (by decide +kernel) Page442.sums4421 <|
    .link (by decide +kernel) Page442.sums4422 <|
    .link (by decide +kernel) Page442.sums4423 <|
    .link (by decide +kernel) Page442.sums4424 <|
    .link (by decide +kernel) Page442.sums4425 <|
    .link (by decide +kernel) Page442.sums4426 <|
    .link (by decide +kernel) Page442.sums4427 <|
    .link (by decide +kernel) Page442.sums4428 <|
    .link (by decide +kernel) Page442.sums4429 <| .nil 4430,
    by decide +kernel⟩

noncomputable def list446 : List Wide := [Page446.cells4460,Page446.cells4461,Page446.cells4462,Page446.cells4463,Page446.cells4464,Page446.cells4465,Page446.cells4466,Page446.cells4467,Page446.cells4468,Page446.cells4469]

noncomputable def total446 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3917001430)),(.ofNat (nat_lit 3917033440)),true⟩,⟨(.ofNat (nat_lit 11063818855)),(.ofNat (nat_lit 11063850866)),true⟩,⟨(.ofNat (nat_lit 89230544219506)),(.ofNat (nat_lit 89230544251517)),true⟩,⟨(.ofNat (nat_lit 32313094639884)),(.ofNat (nat_lit 32313094671894)),true⟩,⟨(.ofNat (nat_lit 7046188948221)),(.ofNat (nat_lit 7046188980231)),true⟩,⟨(.ofNat (nat_lit 12152449778687)),(.ofNat (nat_lit 12152449810701)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 896702345184396)),(.ofNat (nat_lit 896702345751854)),true⟩,⟨(.ofNat (nat_lit 327248057006282)),(.ofNat (nat_lit 327248057266743)),true⟩,⟨(.ofNat (nat_lit 71833654736047)),(.ofNat (nat_lit 71833654825074)),true⟩,⟨(.ofNat (nat_lit 122418560428864)),(.ofNat (nat_lit 122418560551988)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 127568)),(.ofNat (nat_lit 159578)),true⟩,⟨(.ofNat (nat_lit 383108)),(.ofNat (nat_lit 415118)),true⟩,⟨(.ofNat (nat_lit 2620884409)),(.ofNat (nat_lit 2620916419)),true⟩,⟨(.ofNat (nat_lit 1304648447)),(.ofNat (nat_lit 1304680457)),true⟩,⟨(.ofNat (nat_lit 270705493)),(.ofNat (nat_lit 270737503)),true⟩,⟨(.ofNat (nat_lit 593869210)),(.ofNat (nat_lit 593901220)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 32309220791)),(.ofNat (nat_lit 32309252823)),true⟩,⟨(.ofNat (nat_lit 15519108693)),(.ofNat (nat_lit 15519140714)),true⟩,⟨(.ofNat (nat_lit 3154392115)),(.ofNat (nat_lit 3154424128)),true⟩,⟨(.ofNat (nat_lit 6813816914)),(.ofNat (nat_lit 6813848929)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 219224162566257255796)),(.ofNat (nat_lit 219224162566257258516)),true⟩⟩

theorem page446 : Span 4460 4470 list446 total446 :=
  ⟨.link (by decide +kernel) Page446.sums4460 <|
    .link (by decide +kernel) Page446.sums4461 <|
    .link (by decide +kernel) Page446.sums4462 <|
    .link (by decide +kernel) Page446.sums4463 <|
    .link (by decide +kernel) Page446.sums4464 <|
    .link (by decide +kernel) Page446.sums4465 <|
    .link (by decide +kernel) Page446.sums4466 <|
    .link (by decide +kernel) Page446.sums4467 <|
    .link (by decide +kernel) Page446.sums4468 <|
    .link (by decide +kernel) Page446.sums4469 <| .nil 4470,
    by decide +kernel⟩

noncomputable def list450 : List Wide := [Page450.cells4500,Page450.cells4501,Page450.cells4502,Page450.cells4503,Page450.cells4504,Page450.cells4505,Page450.cells4506,Page450.cells4507,Page450.cells4508,Page450.cells4509]

noncomputable def total450 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2648759056)),(.ofNat (nat_lit 2648791067)),true⟩,⟨(.ofNat (nat_lit 7860277979)),(.ofNat (nat_lit 7860309990)),true⟩,⟨(.ofNat (nat_lit 153245161035126)),(.ofNat (nat_lit 153245161067139)),true⟩,⟨(.ofNat (nat_lit 55369126977083)),(.ofNat (nat_lit 55369127009093)),true⟩,⟨(.ofNat (nat_lit 11757852364741)),(.ofNat (nat_lit 11757852396754)),true⟩,⟨(.ofNat (nat_lit 20892716946002)),(.ofNat (nat_lit 20892716978013)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2168966620399212)),(.ofNat (nat_lit 2168966622040608)),true⟩,⟨(.ofNat (nat_lit 779730429780789)),(.ofNat (nat_lit 779730430448017)),true⟩,⟨(.ofNat (nat_lit 167008923448070)),(.ofNat (nat_lit 167008923628763)),true⟩,⟨(.ofNat (nat_lit 288981281237395)),(.ofNat (nat_lit 288981281513699)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 123143407)),(.ofNat (nat_lit 123175417)),true⟩,⟨(.ofNat (nat_lit 319568868)),(.ofNat (nat_lit 319600879)),true⟩,⟨(.ofNat (nat_lit 1444677268856)),(.ofNat (nat_lit 1444677300867)),true⟩,⟨(.ofNat (nat_lit 700176417923)),(.ofNat (nat_lit 700176449934)),true⟩,⟨(.ofNat (nat_lit 122170684886)),(.ofNat (nat_lit 122170716898)),true⟩,⟨(.ofNat (nat_lit 295296212310)),(.ofNat (nat_lit 295296244320)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18001356967674)),(.ofNat (nat_lit 18001357014385)),true⟩,⟨(.ofNat (nat_lit 8378303334564)),(.ofNat (nat_lit 8378303373463)),true⟩,⟨(.ofNat (nat_lit 1410061364883)),(.ofNat (nat_lit 1410061398038)),true⟩,⟨(.ofNat (nat_lit 3380562242127)),(.ofNat (nat_lit 3380562276895)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 101060266061960879494)),(.ofNat (nat_lit 101060266061960882214)),true⟩⟩

theorem page450 : Span 4500 4510 list450 total450 :=
  ⟨.link (by decide +kernel) Page450.sums4500 <|
    .link (by decide +kernel) Page450.sums4501 <|
    .link (by decide +kernel) Page450.sums4502 <|
    .link (by decide +kernel) Page450.sums4503 <|
    .link (by decide +kernel) Page450.sums4504 <|
    .link (by decide +kernel) Page450.sums4505 <|
    .link (by decide +kernel) Page450.sums4506 <|
    .link (by decide +kernel) Page450.sums4507 <|
    .link (by decide +kernel) Page450.sums4508 <|
    .link (by decide +kernel) Page450.sums4509 <| .nil 4510,
    by decide +kernel⟩

noncomputable def list454 : List Wide := [Page454.cells4540,Page454.cells4541,Page454.cells4542,Page454.cells4543,Page454.cells4544,Page454.cells4545,Page454.cells4546,Page454.cells4547,Page454.cells4548,Page454.cells4549]

noncomputable def total454 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2884875936)),(.ofNat (nat_lit 2884907947)),true⟩,⟨(.ofNat (nat_lit 8386767046)),(.ofNat (nat_lit 8386799059)),true⟩,⟨(.ofNat (nat_lit 98184895874341)),(.ofNat (nat_lit 98184895906352)),true⟩,⟨(.ofNat (nat_lit 35370703511668)),(.ofNat (nat_lit 35370703543683)),true⟩,⟨(.ofNat (nat_lit 7736340427334)),(.ofNat (nat_lit 7736340459345)),true⟩,⟨(.ofNat (nat_lit 13455237527717)),(.ofNat (nat_lit 13455237559727)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1222611343244346)),(.ofNat (nat_lit 1222611344107079)),true⟩,⟨(.ofNat (nat_lit 440545267228580)),(.ofNat (nat_lit 440545267597004)),true⟩,⟨(.ofNat (nat_lit 96533097134900)),(.ofNat (nat_lit 96533097248217)),true⟩,⟨(.ofNat (nat_lit 164758587407422)),(.ofNat (nat_lit 164758587571087)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9518204)),(.ofNat (nat_lit 9550215)),true⟩,⟨(.ofNat (nat_lit 24800417)),(.ofNat (nat_lit 24832427)),true⟩,⟨(.ofNat (nat_lit 84496262843)),(.ofNat (nat_lit 84496294853)),true⟩,⟨(.ofNat (nat_lit 39935658103)),(.ofNat (nat_lit 39935690113)),true⟩,⟨(.ofNat (nat_lit 8878881400)),(.ofNat (nat_lit 8878913410)),true⟩,⟨(.ofNat (nat_lit 18049130818)),(.ofNat (nat_lit 18049162828)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 999597068609)),(.ofNat (nat_lit 999597101268)),true⟩,⟨(.ofNat (nat_lit 454130332043)),(.ofNat (nat_lit 454130364357)),true⟩,⟨(.ofNat (nat_lit 98886849969)),(.ofNat (nat_lit 98886882045)),true⟩,⟨(.ofNat (nat_lit 196972061092)),(.ofNat (nat_lit 196972093234)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 167906399467004013098)),(.ofNat (nat_lit 167906399467004015818)),true⟩⟩

theorem page454 : Span 4540 4550 list454 total454 :=
  ⟨.link (by decide +kernel) Page454.sums4540 <|
    .link (by decide +kernel) Page454.sums4541 <|
    .link (by decide +kernel) Page454.sums4542 <|
    .link (by decide +kernel) Page454.sums4543 <|
    .link (by decide +kernel) Page454.sums4544 <|
    .link (by decide +kernel) Page454.sums4545 <|
    .link (by decide +kernel) Page454.sums4546 <|
    .link (by decide +kernel) Page454.sums4547 <|
    .link (by decide +kernel) Page454.sums4548 <|
    .link (by decide +kernel) Page454.sums4549 <| .nil 4550,
    by decide +kernel⟩

noncomputable def list458 : List Wide := [Page458.cells4580,Page458.cells4581,Page458.cells4582,Page458.cells4583,Page458.cells4584,Page458.cells4585,Page458.cells4586,Page458.cells4587,Page458.cells4588,Page458.cells4589]

noncomputable def total458 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4561383484)),(.ofNat (nat_lit 4561415495)),true⟩,⟨(.ofNat (nat_lit 12958353350)),(.ofNat (nat_lit 12958385361)),true⟩,⟨(.ofNat (nat_lit 112891261368490)),(.ofNat (nat_lit 112891261400503)),true⟩,⟨(.ofNat (nat_lit 40360008765515)),(.ofNat (nat_lit 40360008797527)),true⟩,⟨(.ofNat (nat_lit 8985664301780)),(.ofNat (nat_lit 8985664333791)),true⟩,⟨(.ofNat (nat_lit 15170887626742)),(.ofNat (nat_lit 15170887658754)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1178447040071834)),(.ofNat (nat_lit 1178447040821698)),true⟩,⟨(.ofNat (nat_lit 425163329145698)),(.ofNat (nat_lit 425163329479691)),true⟩,⟨(.ofNat (nat_lit 94736525807886)),(.ofNat (nat_lit 94736525915436)),true⟩,⟨(.ofNat (nat_lit 158694482220199)),(.ofNat (nat_lit 158694482372158)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2277216)),(.ofNat (nat_lit 2309226)),true⟩,⟨(.ofNat (nat_lit 5949500)),(.ofNat (nat_lit 5981510)),true⟩,⟨(.ofNat (nat_lit 11205200531)),(.ofNat (nat_lit 11205232541)),true⟩,⟨(.ofNat (nat_lit 5104891108)),(.ofNat (nat_lit 5104923118)),true⟩,⟨(.ofNat (nat_lit 1261480043)),(.ofNat (nat_lit 1261512053)),true⟩,⟨(.ofNat (nat_lit 2315456072)),(.ofNat (nat_lit 2315488082)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 111655288189)),(.ofNat (nat_lit 111655320253)),true⟩,⟨(.ofNat (nat_lit 48596009687)),(.ofNat (nat_lit 48596041722)),true⟩,⟨(.ofNat (nat_lit 11772631761)),(.ofNat (nat_lit 11772663776)),true⟩,⟨(.ofNat (nat_lit 21022461888)),(.ofNat (nat_lit 21022493909)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 250873814033902119838)),(.ofNat (nat_lit 250873814033902122558)),true⟩⟩

theorem page458 : Span 4580 4590 list458 total458 :=
  ⟨.link (by decide +kernel) Page458.sums4580 <|
    .link (by decide +kernel) Page458.sums4581 <|
    .link (by decide +kernel) Page458.sums4582 <|
    .link (by decide +kernel) Page458.sums4583 <|
    .link (by decide +kernel) Page458.sums4584 <|
    .link (by decide +kernel) Page458.sums4585 <|
    .link (by decide +kernel) Page458.sums4586 <|
    .link (by decide +kernel) Page458.sums4587 <|
    .link (by decide +kernel) Page458.sums4588 <|
    .link (by decide +kernel) Page458.sums4589 <| .nil 4590,
    by decide +kernel⟩

noncomputable def list462 : List Wide := [Page462.cells4620,Page462.cells4621,Page462.cells4622,Page462.cells4623,Page462.cells4624,Page462.cells4625,Page462.cells4626,Page462.cells4627,Page462.cells4628,Page462.cells4629]

noncomputable def total462 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2937716602)),(.ofNat (nat_lit 2937748617)),true⟩,⟨(.ofNat (nat_lit 8414136978)),(.ofNat (nat_lit 8414168989)),true⟩,⟨(.ofNat (nat_lit 80872790217791)),(.ofNat (nat_lit 80872790249803)),true⟩,⟨(.ofNat (nat_lit 28785215162657)),(.ofNat (nat_lit 28785215194668)),true⟩,⟨(.ofNat (nat_lit 6425812894519)),(.ofNat (nat_lit 6425812926529)),true⟩,⟨(.ofNat (nat_lit 10813654797141)),(.ofNat (nat_lit 10813654829153)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 903961160243258)),(.ofNat (nat_lit 903961160849605)),true⟩,⟨(.ofNat (nat_lit 324282789340788)),(.ofNat (nat_lit 324282789610025)),true⟩,⟨(.ofNat (nat_lit 72280845726194)),(.ofNat (nat_lit 72280845817001)),true⟩,⟨(.ofNat (nat_lit 120696134542901)),(.ofNat (nat_lit 120696134668448)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3889185)),(.ofNat (nat_lit 3921195)),true⟩,⟨(.ofNat (nat_lit 10123077)),(.ofNat (nat_lit 10155087)),true⟩,⟨(.ofNat (nat_lit 21488201750)),(.ofNat (nat_lit 21488233760)),true⟩,⟨(.ofNat (nat_lit 9475568043)),(.ofNat (nat_lit 9475600053)),true⟩,⟨(.ofNat (nat_lit 2444301388)),(.ofNat (nat_lit 2444333398)),true⟩,⟨(.ofNat (nat_lit 4303486564)),(.ofNat (nat_lit 4303518574)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 227404891447)),(.ofNat (nat_lit 227404923582)),true⟩,⟨(.ofNat (nat_lit 96066358232)),(.ofNat (nat_lit 96066390296)),true⟩,⟨(.ofNat (nat_lit 24320409235)),(.ofNat (nat_lit 24320441259)),true⟩,⟨(.ofNat (nat_lit 41610164550)),(.ofNat (nat_lit 41610196583)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 181865012715022186001)),(.ofNat (nat_lit 181865012715022188721)),true⟩⟩

theorem page462 : Span 4620 4630 list462 total462 :=
  ⟨.link (by decide +kernel) Page462.sums4620 <|
    .link (by decide +kernel) Page462.sums4621 <|
    .link (by decide +kernel) Page462.sums4622 <|
    .link (by decide +kernel) Page462.sums4623 <|
    .link (by decide +kernel) Page462.sums4624 <|
    .link (by decide +kernel) Page462.sums4625 <|
    .link (by decide +kernel) Page462.sums4626 <|
    .link (by decide +kernel) Page462.sums4627 <|
    .link (by decide +kernel) Page462.sums4628 <|
    .link (by decide +kernel) Page462.sums4629 <| .nil 4630,
    by decide +kernel⟩

noncomputable def list466 : List Wide := [Page466.cells4660,Page466.cells4661,Page466.cells4662,Page466.cells4663,Page466.cells4664,Page466.cells4665,Page466.cells4666,Page466.cells4667,Page466.cells4668,Page466.cells4669]

noncomputable def total466 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3051071616)),(.ofNat (nat_lit 3051103627)),true⟩,⟨(.ofNat (nat_lit 8760535786)),(.ofNat (nat_lit 8760567799)),true⟩,⟨(.ofNat (nat_lit 101595667431947)),(.ofNat (nat_lit 101595667463957)),true⟩,⟨(.ofNat (nat_lit 36118193225839)),(.ofNat (nat_lit 36118193257850)),true⟩,⟨(.ofNat (nat_lit 8039650547489)),(.ofNat (nat_lit 8039650579502)),true⟩,⟨(.ofNat (nat_lit 13485338011170)),(.ofNat (nat_lit 13485338043182)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1195591451627446)),(.ofNat (nat_lit 1195591452449970)),true⟩,⟨(.ofNat (nat_lit 427840455697257)),(.ofNat (nat_lit 427840456051156)),true⟩,⟨(.ofNat (nat_lit 94958640710320)),(.ofNat (nat_lit 94958640821222)),true⟩,⟨(.ofNat (nat_lit 158354632460760)),(.ofNat (nat_lit 158354632618537)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17719841)),(.ofNat (nat_lit 17751851)),true⟩,⟨(.ofNat (nat_lit 46121354)),(.ofNat (nat_lit 46153364)),true⟩,⟨(.ofNat (nat_lit 190434062504)),(.ofNat (nat_lit 190434094514)),true⟩,⟨(.ofNat (nat_lit 85749369447)),(.ofNat (nat_lit 85749401457)),true⟩,⟨(.ofNat (nat_lit 21202872286)),(.ofNat (nat_lit 21202904296)),true⟩,⟨(.ofNat (nat_lit 37101961633)),(.ofNat (nat_lit 37101993644)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2279704022941)),(.ofNat (nat_lit 2279704056448)),true⟩,⟨(.ofNat (nat_lit 986602598683)),(.ofNat (nat_lit 986602631356)),true⟩,⟨(.ofNat (nat_lit 239427607202)),(.ofNat (nat_lit 239427639374)),true⟩,⟨(.ofNat (nat_lit 409509482670)),(.ofNat (nat_lit 409509514958)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 172583980016286094924)),(.ofNat (nat_lit 172583980016286097646)),true⟩⟩

theorem page466 : Span 4660 4670 list466 total466 :=
  ⟨.link (by decide +kernel) Page466.sums4660 <|
    .link (by decide +kernel) Page466.sums4661 <|
    .link (by decide +kernel) Page466.sums4662 <|
    .link (by decide +kernel) Page466.sums4663 <|
    .link (by decide +kernel) Page466.sums4664 <|
    .link (by decide +kernel) Page466.sums4665 <|
    .link (by decide +kernel) Page466.sums4666 <|
    .link (by decide +kernel) Page466.sums4667 <|
    .link (by decide +kernel) Page466.sums4668 <|
    .link (by decide +kernel) Page466.sums4669 <| .nil 4670,
    by decide +kernel⟩

noncomputable def list470 : List Wide := [Page470.cells4700,Page470.cells4701,Page470.cells4702,Page470.cells4703,Page470.cells4704,Page470.cells4705,Page470.cells4706,Page470.cells4707,Page470.cells4708,Page470.cells4709]

noncomputable def total470 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4718030389)),(.ofNat (nat_lit 4718062405)),true⟩,⟨(.ofNat (nat_lit 13166768014)),(.ofNat (nat_lit 13166800027)),true⟩,⟨(.ofNat (nat_lit 118804176027219)),(.ofNat (nat_lit 118804176059232)),true⟩,⟨(.ofNat (nat_lit 41557709684583)),(.ofNat (nat_lit 41557709716597)),true⟩,⟨(.ofNat (nat_lit 9400359560261)),(.ofNat (nat_lit 9400359592272)),true⟩,⟨(.ofNat (nat_lit 15140677281927)),(.ofNat (nat_lit 15140677313939)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1053950804019051)),(.ofNat (nat_lit 1053950804640175)),true⟩,⟨(.ofNat (nat_lit 376599406620936)),(.ofNat (nat_lit 376599406908921)),true⟩,⟨(.ofNat (nat_lit 85402725210714)),(.ofNat (nat_lit 85402725308772)),true⟩,⟨(.ofNat (nat_lit 138336600537027)),(.ofNat (nat_lit 138336600671419)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 2374)),(.ofNat (nat_lit 29635)),true⟩,⟨(.ofNat (nat_lit 25959)),(.ofNat (nat_lit 57969)),true⟩,⟨(.ofNat (nat_lit 811022024)),(.ofNat (nat_lit 811054034)),true⟩,⟨(.ofNat (nat_lit 322850779)),(.ofNat (nat_lit 322882789)),true⟩,⟨(.ofNat (nat_lit 91391595)),(.ofNat (nat_lit 91423605)),true⟩,⟨(.ofNat (nat_lit 132900180)),(.ofNat (nat_lit 132932190)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9668525580)),(.ofNat (nat_lit 9668557595)),true⟩,⟨(.ofNat (nat_lit 3737246230)),(.ofNat (nat_lit 3737278242)),true⟩,⟨(.ofNat (nat_lit 1037196019)),(.ofNat (nat_lit 1037228029)),true⟩,⟨(.ofNat (nat_lit 1488151252)),(.ofNat (nat_lit 1488183262)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 263434324527271732205)),(.ofNat (nat_lit 263434324527271734927)),true⟩⟩

theorem page470 : Span 4700 4710 list470 total470 :=
  ⟨.link (by decide +kernel) Page470.sums4700 <|
    .link (by decide +kernel) Page470.sums4701 <|
    .link (by decide +kernel) Page470.sums4702 <|
    .link (by decide +kernel) Page470.sums4703 <|
    .link (by decide +kernel) Page470.sums4704 <|
    .link (by decide +kernel) Page470.sums4705 <|
    .link (by decide +kernel) Page470.sums4706 <|
    .link (by decide +kernel) Page470.sums4707 <|
    .link (by decide +kernel) Page470.sums4708 <|
    .link (by decide +kernel) Page470.sums4709 <| .nil 4710,
    by decide +kernel⟩

noncomputable def list474 : List Wide := [Page474.cells4740,Page474.cells4741,Page474.cells4742,Page474.cells4743,Page474.cells4744,Page474.cells4745,Page474.cells4746,Page474.cells4747,Page474.cells4748,Page474.cells4749]

noncomputable def total474 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2950108038)),(.ofNat (nat_lit 2950140048)),true⟩,⟨(.ofNat (nat_lit 8587933725)),(.ofNat (nat_lit 8587965739)),true⟩,⟨(.ofNat (nat_lit 107187360884056)),(.ofNat (nat_lit 107187360916069)),true⟩,⟨(.ofNat (nat_lit 38634855319002)),(.ofNat (nat_lit 38634855351014)),true⟩,⟨(.ofNat (nat_lit 8471404286943)),(.ofNat (nat_lit 8471404318954)),true⟩,⟨(.ofNat (nat_lit 14593497970700)),(.ofNat (nat_lit 14593498002713)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1332930523282728)),(.ofNat (nat_lit 1332930524220547)),true⟩,⟨(.ofNat (nat_lit 480073011022452)),(.ofNat (nat_lit 480073011420905)),true⟩,⟨(.ofNat (nat_lit 105328999781728)),(.ofNat (nat_lit 105328999902354)),true⟩,⟨(.ofNat (nat_lit 178540067615551)),(.ofNat (nat_lit 178540067790312)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21030130)),(.ofNat (nat_lit 21062140)),true⟩,⟨(.ofNat (nat_lit 54747169)),(.ofNat (nat_lit 54779179)),true⟩,⟨(.ofNat (nat_lit 199061943150)),(.ofNat (nat_lit 199061975160)),true⟩,⟨(.ofNat (nat_lit 91619016497)),(.ofNat (nat_lit 91619048507)),true⟩,⟨(.ofNat (nat_lit 21250699053)),(.ofNat (nat_lit 21250731063)),true⟩,⟨(.ofNat (nat_lit 39324453737)),(.ofNat (nat_lit 39324485747)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2340354681843)),(.ofNat (nat_lit 2340354715377)),true⟩,⟨(.ofNat (nat_lit 1032628027340)),(.ofNat (nat_lit 1032628060032)),true⟩,⟨(.ofNat (nat_lit 234791763329)),(.ofNat (nat_lit 234791795498)),true⟩,⟨(.ofNat (nat_lit 423709765413)),(.ofNat (nat_lit 423709797705)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 145120016395636598418)),(.ofNat (nat_lit 145120016395636601138)),true⟩⟩

theorem page474 : Span 4740 4750 list474 total474 :=
  ⟨.link (by decide +kernel) Page474.sums4740 <|
    .link (by decide +kernel) Page474.sums4741 <|
    .link (by decide +kernel) Page474.sums4742 <|
    .link (by decide +kernel) Page474.sums4743 <|
    .link (by decide +kernel) Page474.sums4744 <|
    .link (by decide +kernel) Page474.sums4745 <|
    .link (by decide +kernel) Page474.sums4746 <|
    .link (by decide +kernel) Page474.sums4747 <|
    .link (by decide +kernel) Page474.sums4748 <|
    .link (by decide +kernel) Page474.sums4749 <| .nil 4750,
    by decide +kernel⟩

noncomputable def list478 : List Wide := [Page478.cells4780,Page478.cells4781,Page478.cells4782,Page478.cells4783,Page478.cells4784,Page478.cells4785,Page478.cells4786,Page478.cells4787,Page478.cells4788,Page478.cells4789]

noncomputable def total478 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2754891165)),(.ofNat (nat_lit 2754923175)),true⟩,⟨(.ofNat (nat_lit 8126203562)),(.ofNat (nat_lit 8126235573)),true⟩,⟨(.ofNat (nat_lit 139642371040918)),(.ofNat (nat_lit 139642371072928)),true⟩,⟨(.ofNat (nat_lit 50255249374605)),(.ofNat (nat_lit 50255249406615)),true⟩,⟨(.ofNat (nat_lit 10834876518292)),(.ofNat (nat_lit 10834876550303)),true⟩,⟨(.ofNat (nat_lit 18889845294682)),(.ofNat (nat_lit 18889845326693)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1898254542390446)),(.ofNat (nat_lit 1898254543801116)),true⟩,⟨(.ofNat (nat_lit 681048761687311)),(.ofNat (nat_lit 681048762266148)),true⟩,⟨(.ofNat (nat_lit 147445159084191)),(.ofNat (nat_lit 147445159245700)),true⟩,⟨(.ofNat (nat_lit 251889454120448)),(.ofNat (nat_lit 251889454363022)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 87415083)),(.ofNat (nat_lit 87447093)),true⟩,⟨(.ofNat (nat_lit 226776257)),(.ofNat (nat_lit 226808268)),true⟩,⟨(.ofNat (nat_lit 955328064081)),(.ofNat (nat_lit 955328096091)),true⟩,⟨(.ofNat (nat_lit 437040011989)),(.ofNat (nat_lit 437040043999)),true⟩,⟨(.ofNat (nat_lit 89197699257)),(.ofNat (nat_lit 89197731269)),true⟩,⟨(.ofNat (nat_lit 179541209832)),(.ofNat (nat_lit 179541241842)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11590651617021)),(.ofNat (nat_lit 11590651658928)),true⟩,⟨(.ofNat (nat_lit 5075740023058)),(.ofNat (nat_lit 5075740059429)),true⟩,⟨(.ofNat (nat_lit 1005615022587)),(.ofNat (nat_lit 1005615055455)),true⟩,⟨(.ofNat (nat_lit 1986348770891)),(.ofNat (nat_lit 1986348804592)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 119169559931927448452)),(.ofNat (nat_lit 119169559931927451174)),true⟩⟩

theorem page478 : Span 4780 4790 list478 total478 :=
  ⟨.link (by decide +kernel) Page478.sums4780 <|
    .link (by decide +kernel) Page478.sums4781 <|
    .link (by decide +kernel) Page478.sums4782 <|
    .link (by decide +kernel) Page478.sums4783 <|
    .link (by decide +kernel) Page478.sums4784 <|
    .link (by decide +kernel) Page478.sums4785 <|
    .link (by decide +kernel) Page478.sums4786 <|
    .link (by decide +kernel) Page478.sums4787 <|
    .link (by decide +kernel) Page478.sums4788 <|
    .link (by decide +kernel) Page478.sums4789 <| .nil 4790,
    by decide +kernel⟩

noncomputable def list482 : List Wide := [Page482.cells4820,Page482.cells4821,Page482.cells4822,Page482.cells4823,Page482.cells4824,Page482.cells4825,Page482.cells4826,Page482.cells4827,Page482.cells4828,Page482.cells4829]

noncomputable def total482 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2888447607)),(.ofNat (nat_lit 2888479617)),true⟩,⟨(.ofNat (nat_lit 8551350651)),(.ofNat (nat_lit 8551382662)),true⟩,⟨(.ofNat (nat_lit 172135394327657)),(.ofNat (nat_lit 172135394359668)),true⟩,⟨(.ofNat (nat_lit 61803600381014)),(.ofNat (nat_lit 61803600413025)),true⟩,⟨(.ofNat (nat_lit 13332836462479)),(.ofNat (nat_lit 13332836494490)),true⟩,⟨(.ofNat (nat_lit 23081404328961)),(.ofNat (nat_lit 23081404360972)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2372912609382304)),(.ofNat (nat_lit 2372912611164357)),true⟩,⟨(.ofNat (nat_lit 849165818094931)),(.ofNat (nat_lit 849165818817159)),true⟩,⟨(.ofNat (nat_lit 183784970738193)),(.ofNat (nat_lit 183784970933184)),true⟩,⟨(.ofNat (nat_lit 312549845023617)),(.ofNat (nat_lit 312549845319999)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 109747451)),(.ofNat (nat_lit 109779461)),true⟩,⟨(.ofNat (nat_lit 286512558)),(.ofNat (nat_lit 286544568)),true⟩,⟨(.ofNat (nat_lit 1436688844215)),(.ofNat (nat_lit 1436688876225)),true⟩,⟨(.ofNat (nat_lit 633211449986)),(.ofNat (nat_lit 633211481997)),true⟩,⟨(.ofNat (nat_lit 130295223276)),(.ofNat (nat_lit 130295255286)),true⟩,⟨(.ofNat (nat_lit 245353439276)),(.ofNat (nat_lit 245353471286)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17093878865443)),(.ofNat (nat_lit 17093878911989)),true⟩,⟨(.ofNat (nat_lit 7225267428266)),(.ofNat (nat_lit 7225267466449)),true⟩,⟨(.ofNat (nat_lit 1435812538944)),(.ofNat (nat_lit 1435812572164)),true⟩,⟨(.ofNat (nat_lit 2670939374066)),(.ofNat (nat_lit 2670939408330)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 105998572999253608580)),(.ofNat (nat_lit 105998572999253611300)),true⟩⟩

theorem page482 : Span 4820 4830 list482 total482 :=
  ⟨.link (by decide +kernel) Page482.sums4820 <|
    .link (by decide +kernel) Page482.sums4821 <|
    .link (by decide +kernel) Page482.sums4822 <|
    .link (by decide +kernel) Page482.sums4823 <|
    .link (by decide +kernel) Page482.sums4824 <|
    .link (by decide +kernel) Page482.sums4825 <|
    .link (by decide +kernel) Page482.sums4826 <|
    .link (by decide +kernel) Page482.sums4827 <|
    .link (by decide +kernel) Page482.sums4828 <|
    .link (by decide +kernel) Page482.sums4829 <| .nil 4830,
    by decide +kernel⟩

noncomputable def list486 : List Wide := [Page486.cells4860,Page486.cells4861,Page486.cells4862,Page486.cells4863,Page486.cells4864,Page486.cells4865,Page486.cells4866,Page486.cells4867,Page486.cells4868,Page486.cells4869]

noncomputable def total486 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2371805568)),(.ofNat (nat_lit 2371837578)),true⟩,⟨(.ofNat (nat_lit 7076248989)),(.ofNat (nat_lit 7076281001)),true⟩,⟨(.ofNat (nat_lit 162427233476097)),(.ofNat (nat_lit 162427233508107)),true⟩,⟨(.ofNat (nat_lit 58082220611329)),(.ofNat (nat_lit 58082220643339)),true⟩,⟨(.ofNat (nat_lit 12427235395223)),(.ofNat (nat_lit 12427235427235)),true⟩,⟨(.ofNat (nat_lit 21627335350740)),(.ofNat (nat_lit 21627335382751)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2304474575880129)),(.ofNat (nat_lit 2304474577646915)),true⟩,⟨(.ofNat (nat_lit 822252366631803)),(.ofNat (nat_lit 822252367343702)),true⟩,⟨(.ofNat (nat_lit 176943281661898)),(.ofNat (nat_lit 176943281853222)),true⟩,⟨(.ofNat (nat_lit 302042412750968)),(.ofNat (nat_lit 302042413042497)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 142808390)),(.ofNat (nat_lit 142840400)),true⟩,⟨(.ofNat (nat_lit 370687846)),(.ofNat (nat_lit 370719857)),true⟩,⟨(.ofNat (nat_lit 1799503172127)),(.ofNat (nat_lit 1799503204138)),true⟩,⟨(.ofNat (nat_lit 758078298685)),(.ofNat (nat_lit 758078330697)),true⟩,⟨(.ofNat (nat_lit 144178767102)),(.ofNat (nat_lit 144178799112)),true⟩,⟨(.ofNat (nat_lit 289077814430)),(.ofNat (nat_lit 289077846440)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 21691737939093)),(.ofNat (nat_lit 21691737995243)),true⟩,⟨(.ofNat (nat_lit 8706204513791)),(.ofNat (nat_lit 8706204555381)),true⟩,⟨(.ofNat (nat_lit 1577006831761)),(.ofNat (nat_lit 1577006865470)),true⟩,⟨(.ofNat (nat_lit 3141155344965)),(.ofNat (nat_lit 3141155380359)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 88785420505091743006)),(.ofNat (nat_lit 88785420505091745727)),true⟩⟩

theorem page486 : Span 4860 4870 list486 total486 :=
  ⟨.link (by decide +kernel) Page486.sums4860 <|
    .link (by decide +kernel) Page486.sums4861 <|
    .link (by decide +kernel) Page486.sums4862 <|
    .link (by decide +kernel) Page486.sums4863 <|
    .link (by decide +kernel) Page486.sums4864 <|
    .link (by decide +kernel) Page486.sums4865 <|
    .link (by decide +kernel) Page486.sums4866 <|
    .link (by decide +kernel) Page486.sums4867 <|
    .link (by decide +kernel) Page486.sums4868 <|
    .link (by decide +kernel) Page486.sums4869 <| .nil 4870,
    by decide +kernel⟩

noncomputable def list490 : List Wide := [Page490.cells4900,Page490.cells4901,Page490.cells4902,Page490.cells4903,Page490.cells4904,Page490.cells4905,Page490.cells4906,Page490.cells4907,Page490.cells4908,Page490.cells4909]

noncomputable def total490 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2205664357)),(.ofNat (nat_lit 2205696368)),true⟩,⟨(.ofNat (nat_lit 6601144377)),(.ofNat (nat_lit 6601176390)),true⟩,⟨(.ofNat (nat_lit 179531020903430)),(.ofNat (nat_lit 179531020935441)),true⟩,⟨(.ofNat (nat_lit 63874382478767)),(.ofNat (nat_lit 63874382510778)),true⟩,⟨(.ofNat (nat_lit 13679013475856)),(.ofNat (nat_lit 13679013507866)),true⟩,⟨(.ofNat (nat_lit 23614513639068)),(.ofNat (nat_lit 23614513671079)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2673080487823750)),(.ofNat (nat_lit 2673080489935054)),true⟩,⟨(.ofNat (nat_lit 949544076360221)),(.ofNat (nat_lit 949544077197837)),true⟩,⟨(.ofNat (nat_lit 204256604945398)),(.ofNat (nat_lit 204256605164989)),true⟩,⟨(.ofNat (nat_lit 346949452004478)),(.ofNat (nat_lit 346949452341731)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 173524467)),(.ofNat (nat_lit 173556477)),true⟩,⟨(.ofNat (nat_lit 449571632)),(.ofNat (nat_lit 449603642)),true⟩,⟨(.ofNat (nat_lit 2588391041385)),(.ofNat (nat_lit 2588391073395)),true⟩,⟨(.ofNat (nat_lit 1043786424682)),(.ofNat (nat_lit 1043786456692)),true⟩,⟨(.ofNat (nat_lit 201838893113)),(.ofNat (nat_lit 201838925123)),true⟩,⟨(.ofNat (nat_lit 379783459402)),(.ofNat (nat_lit 379783491413)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 32482933459022)),(.ofNat (nat_lit 32482933528789)),true⟩,⟨(.ofNat (nat_lit 12482696035951)),(.ofNat (nat_lit 12482696082279)),true⟩,⟨(.ofNat (nat_lit 2282616385177)),(.ofNat (nat_lit 2282616419736)),true⟩,⟨(.ofNat (nat_lit 4284170412245)),(.ofNat (nat_lit 4284170449046)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74437263081884005042)),(.ofNat (nat_lit 74437263081884007762)),true⟩⟩

theorem page490 : Span 4900 4910 list490 total490 :=
  ⟨.link (by decide +kernel) Page490.sums4900 <|
    .link (by decide +kernel) Page490.sums4901 <|
    .link (by decide +kernel) Page490.sums4902 <|
    .link (by decide +kernel) Page490.sums4903 <|
    .link (by decide +kernel) Page490.sums4904 <|
    .link (by decide +kernel) Page490.sums4905 <|
    .link (by decide +kernel) Page490.sums4906 <|
    .link (by decide +kernel) Page490.sums4907 <|
    .link (by decide +kernel) Page490.sums4908 <|
    .link (by decide +kernel) Page490.sums4909 <| .nil 4910,
    by decide +kernel⟩

noncomputable def list494 : List Wide := [Page494.cells4940,Page494.cells4941,Page494.cells4942,Page494.cells4943,Page494.cells4944,Page494.cells4945,Page494.cells4946,Page494.cells4947,Page494.cells4948,Page494.cells4949]

noncomputable def total494 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2522800187)),(.ofNat (nat_lit 2522832198)),true⟩,⟨(.ofNat (nat_lit 7572697287)),(.ofNat (nat_lit 7572729298)),true⟩,⟨(.ofNat (nat_lit 218404739817797)),(.ofNat (nat_lit 218404739849807)),true⟩,⟨(.ofNat (nat_lit 77764939421527)),(.ofNat (nat_lit 77764939453538)),true⟩,⟨(.ofNat (nat_lit 16645830955262)),(.ofNat (nat_lit 16645830987272)),true⟩,⟨(.ofNat (nat_lit 28714023028500)),(.ofNat (nat_lit 28714023060511)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3219218206708309)),(.ofNat (nat_lit 3219218209241128)),true⟩,⟨(.ofNat (nat_lit 1143723726439299)),(.ofNat (nat_lit 1143723727440758)),true⟩,⟨(.ofNat (nat_lit 245932587279202)),(.ofNat (nat_lit 245932587536968)),true⟩,⟨(.ofNat (nat_lit 417471807134463)),(.ofNat (nat_lit 417471807533455)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 160210397)),(.ofNat (nat_lit 160242408)),true⟩,⟨(.ofNat (nat_lit 416586643)),(.ofNat (nat_lit 416618654)),true⟩,⟨(.ofNat (nat_lit 2674580810175)),(.ofNat (nat_lit 2674580842185)),true⟩,⟨(.ofNat (nat_lit 1056658592809)),(.ofNat (nat_lit 1056658624820)),true⟩,⟨(.ofNat (nat_lit 202065188746)),(.ofNat (nat_lit 202065220757)),true⟩,⟨(.ofNat (nat_lit 368764026689)),(.ofNat (nat_lit 368764058699)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 32668744838356)),(.ofNat (nat_lit 32668744907842)),true⟩,⟨(.ofNat (nat_lit 12318908094391)),(.ofNat (nat_lit 12318908140348)),true⟩,⟨(.ofNat (nat_lit 2220158367137)),(.ofNat (nat_lit 2220158401583)),true⟩,⟨(.ofNat (nat_lit 4066973844801)),(.ofNat (nat_lit 4066973881296)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 77594155861067592887)),(.ofNat (nat_lit 77594155861067595608)),true⟩⟩

theorem page494 : Span 4940 4950 list494 total494 :=
  ⟨.link (by decide +kernel) Page494.sums4940 <|
    .link (by decide +kernel) Page494.sums4941 <|
    .link (by decide +kernel) Page494.sums4942 <|
    .link (by decide +kernel) Page494.sums4943 <|
    .link (by decide +kernel) Page494.sums4944 <|
    .link (by decide +kernel) Page494.sums4945 <|
    .link (by decide +kernel) Page494.sums4946 <|
    .link (by decide +kernel) Page494.sums4947 <|
    .link (by decide +kernel) Page494.sums4948 <|
    .link (by decide +kernel) Page494.sums4949 <| .nil 4950,
    by decide +kernel⟩

noncomputable def list498 : List Wide := [Page498.cells4980,Page498.cells4981,Page498.cells4982,Page498.cells4983,Page498.cells4984,Page498.cells4985,Page498.cells4986,Page498.cells4987,Page498.cells4988,Page498.cells4989]

noncomputable def total498 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2196606685)),(.ofNat (nat_lit 2196638697)),true⟩,⟨(.ofNat (nat_lit 6648737824)),(.ofNat (nat_lit 6648769835)),true⟩,⟨(.ofNat (nat_lit 253554085139983)),(.ofNat (nat_lit 253554085171994)),true⟩,⟨(.ofNat (nat_lit 89201449010781)),(.ofNat (nat_lit 89201449042793)),true⟩,⟨(.ofNat (nat_lit 19294651560184)),(.ofNat (nat_lit 19294651592194)),true⟩,⟨(.ofNat (nat_lit 32756912620675)),(.ofNat (nat_lit 32756912652685)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3968166530022991)),(.ofNat (nat_lit 3968166533218432)),true⟩,⟨(.ofNat (nat_lit 1398637168629732)),(.ofNat (nat_lit 1398637169871888)),true⟩,⟨(.ofNat (nat_lit 302627532661935)),(.ofNat (nat_lit 302627532975803)),true⟩,⟨(.ofNat (nat_lit 508918839542947)),(.ofNat (nat_lit 508918840031315)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 463585478)),(.ofNat (nat_lit 463617489)),true⟩,⟨(.ofNat (nat_lit 1200074666)),(.ofNat (nat_lit 1200106678)),true⟩,⟨(.ofNat (nat_lit 6565668337338)),(.ofNat (nat_lit 6565668369349)),true⟩,⟨(.ofNat (nat_lit 2302068538907)),(.ofNat (nat_lit 2302068570919)),true⟩,⟨(.ofNat (nat_lit 535160259747)),(.ofNat (nat_lit 535160291757)),true⟩,⟨(.ofNat (nat_lit 851547787923)),(.ofNat (nat_lit 851547819933)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 80699964358954)),(.ofNat (nat_lit 80699964498970)),true⟩,⟨(.ofNat (nat_lit 26570916452928)),(.ofNat (nat_lit 26570916519271)),true⟩,⟨(.ofNat (nat_lit 5892800270471)),(.ofNat (nat_lit 5892800309919)),true⟩,⟨(.ofNat (nat_lit 9216364428735)),(.ofNat (nat_lit 9216364472305)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 57014121990018744168)),(.ofNat (nat_lit 57014121990018746889)),true⟩⟩

theorem page498 : Span 4980 4990 list498 total498 :=
  ⟨.link (by decide +kernel) Page498.sums4980 <|
    .link (by decide +kernel) Page498.sums4981 <|
    .link (by decide +kernel) Page498.sums4982 <|
    .link (by decide +kernel) Page498.sums4983 <|
    .link (by decide +kernel) Page498.sums4984 <|
    .link (by decide +kernel) Page498.sums4985 <|
    .link (by decide +kernel) Page498.sums4986 <|
    .link (by decide +kernel) Page498.sums4987 <|
    .link (by decide +kernel) Page498.sums4988 <|
    .link (by decide +kernel) Page498.sums4989 <| .nil 4990,
    by decide +kernel⟩

noncomputable def list502 : List Wide := [Page502.cells5020,Page502.cells5021,Page502.cells5022,Page502.cells5023,Page502.cells5024,Page502.cells5025,Page502.cells5026,Page502.cells5027,Page502.cells5028,Page502.cells5029]

noncomputable def total502 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2029451707)),(.ofNat (nat_lit 2029483717)),true⟩,⟨(.ofNat (nat_lit 6127645531)),(.ofNat (nat_lit 6127677542)),true⟩,⟨(.ofNat (nat_lit 231272059432461)),(.ofNat (nat_lit 231272059464472)),true⟩,⟨(.ofNat (nat_lit 81087100146223)),(.ofNat (nat_lit 81087100178233)),true⟩,⟨(.ofNat (nat_lit 17592325174658)),(.ofNat (nat_lit 17592325206668)),true⟩,⟨(.ofNat (nat_lit 29637567790447)),(.ofNat (nat_lit 29637567822457)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3508776290618828)),(.ofNat (nat_lit 3508776293396203)),true⟩,⟨(.ofNat (nat_lit 1235180684496790)),(.ofNat (nat_lit 1235180685582126)),true⟩,⟨(.ofNat (nat_lit 267841813152102)),(.ofNat (nat_lit 267841813430700)),true⟩,⟨(.ofNat (nat_lit 448563913489345)),(.ofNat (nat_lit 448563913918814)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 372011617)),(.ofNat (nat_lit 372043627)),true⟩,⟨(.ofNat (nat_lit 962664649)),(.ofNat (nat_lit 962696659)),true⟩,⟨(.ofNat (nat_lit 5229384308074)),(.ofNat (nat_lit 5229384340086)),true⟩,⟨(.ofNat (nat_lit 1691554013298)),(.ofNat (nat_lit 1691554045308)),true⟩,⟨(.ofNat (nat_lit 415936242987)),(.ofNat (nat_lit 415936274998)),true⟩,⟨(.ofNat (nat_lit 592973610682)),(.ofNat (nat_lit 592973642692)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 62180316664139)),(.ofNat (nat_lit 62180316777375)),true⟩,⟨(.ofNat (nat_lit 18878924434889)),(.ofNat (nat_lit 18878924490534)),true⟩,⟨(.ofNat (nat_lit 4390514885382)),(.ofNat (nat_lit 4390514922707)),true⟩,⟨(.ofNat (nat_lit 6165746994713)),(.ofNat (nat_lit 6165747034150)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 53824352221682083919)),(.ofNat (nat_lit 53824352221682086639)),true⟩⟩

theorem page502 : Span 5020 5030 list502 total502 :=
  ⟨.link (by decide +kernel) Page502.sums5020 <|
    .link (by decide +kernel) Page502.sums5021 <|
    .link (by decide +kernel) Page502.sums5022 <|
    .link (by decide +kernel) Page502.sums5023 <|
    .link (by decide +kernel) Page502.sums5024 <|
    .link (by decide +kernel) Page502.sums5025 <|
    .link (by decide +kernel) Page502.sums5026 <|
    .link (by decide +kernel) Page502.sums5027 <|
    .link (by decide +kernel) Page502.sums5028 <|
    .link (by decide +kernel) Page502.sums5029 <| .nil 5030,
    by decide +kernel⟩

noncomputable def list506 : List Wide := [Page506.cells5060,Page506.cells5061,Page506.cells5062,Page506.cells5063,Page506.cells5064,Page506.cells5065,Page506.cells5066,Page506.cells5067,Page506.cells5068,Page506.cells5069]

noncomputable def total506 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2253309146)),(.ofNat (nat_lit 2253341158)),true⟩,⟨(.ofNat (nat_lit 6812526234)),(.ofNat (nat_lit 6812558244)),true⟩,⟨(.ofNat (nat_lit 259720160229407)),(.ofNat (nat_lit 259720160261417)),true⟩,⟨(.ofNat (nat_lit 91049718130203)),(.ofNat (nat_lit 91049718162213)),true⟩,⟨(.ofNat (nat_lit 19719882754007)),(.ofNat (nat_lit 19719882786018)),true⟩,⟨(.ofNat (nat_lit 33220894066074)),(.ofNat (nat_lit 33220894098084)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3938828404199525)),(.ofNat (nat_lit 3938828407329883)),true⟩,⟨(.ofNat (nat_lit 1385985767861461)),(.ofNat (nat_lit 1385985769080333)),true⟩,⟨(.ofNat (nat_lit 300128356021715)),(.ofNat (nat_lit 300128356331055)),true⟩,⟨(.ofNat (nat_lit 502639580800067)),(.ofNat (nat_lit 502639581278991)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 349367899)),(.ofNat (nat_lit 349399909)),true⟩,⟨(.ofNat (nat_lit 903583247)),(.ofNat (nat_lit 903615259)),true⟩,⟨(.ofNat (nat_lit 5253729415064)),(.ofNat (nat_lit 5253729447074)),true⟩,⟨(.ofNat (nat_lit 1634091719276)),(.ofNat (nat_lit 1634091751286)),true⟩,⟨(.ofNat (nat_lit 394575386204)),(.ofNat (nat_lit 394575418215)),true⟩,⟨(.ofNat (nat_lit 537705871960)),(.ofNat (nat_lit 537705903970)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 62149391251261)),(.ofNat (nat_lit 62149391365205)),true⟩,⟨(.ofNat (nat_lit 18123072918930)),(.ofNat (nat_lit 18123072973787)),true⟩,⟨(.ofNat (nat_lit 4103789171226)),(.ofNat (nat_lit 4103789208193)),true⟩,⟨(.ofNat (nat_lit 5532470143862)),(.ofNat (nat_lit 5532470182526)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 56652019550056339780)),(.ofNat (nat_lit 56652019550056342501)),true⟩⟩

theorem page506 : Span 5060 5070 list506 total506 :=
  ⟨.link (by decide +kernel) Page506.sums5060 <|
    .link (by decide +kernel) Page506.sums5061 <|
    .link (by decide +kernel) Page506.sums5062 <|
    .link (by decide +kernel) Page506.sums5063 <|
    .link (by decide +kernel) Page506.sums5064 <|
    .link (by decide +kernel) Page506.sums5065 <|
    .link (by decide +kernel) Page506.sums5066 <|
    .link (by decide +kernel) Page506.sums5067 <|
    .link (by decide +kernel) Page506.sums5068 <|
    .link (by decide +kernel) Page506.sums5069 <| .nil 5070,
    by decide +kernel⟩

noncomputable def list510 : List Wide := [Page510.cells5100,Page510.cells5101,Page510.cells5102,Page510.cells5103,Page510.cells5104,Page510.cells5105,Page510.cells5106,Page510.cells5107,Page510.cells5108,Page510.cells5109]

noncomputable def total510 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2650999096)),(.ofNat (nat_lit 2651031107)),true⟩,⟨(.ofNat (nat_lit 8083218309)),(.ofNat (nat_lit 8083250319)),true⟩,⟨(.ofNat (nat_lit 401863726389920)),(.ofNat (nat_lit 401863726421931)),true⟩,⟨(.ofNat (nat_lit 140668958796439)),(.ofNat (nat_lit 140668958828449)),true⟩,⟨(.ofNat (nat_lit 30391475827514)),(.ofNat (nat_lit 30391475859524)),true⟩,⟨(.ofNat (nat_lit 51164882038931)),(.ofNat (nat_lit 51164882070941)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6633067273318971)),(.ofNat (nat_lit 6633067278879855)),true⟩,⟨(.ofNat (nat_lit 2326434411218856)),(.ofNat (nat_lit 2326434413336913)),true⟩,⟨(.ofNat (nat_lit 502121307306235)),(.ofNat (nat_lit 502121307819658)),true⟩,⟨(.ofNat (nat_lit 840455319753260)),(.ofNat (nat_lit 840455320563657)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 414963381)),(.ofNat (nat_lit 414995392)),true⟩,⟨(.ofNat (nat_lit 1074374185)),(.ofNat (nat_lit 1074406195)),true⟩,⟨(.ofNat (nat_lit 8947772228842)),(.ofNat (nat_lit 8947772260853)),true⟩,⟨(.ofNat (nat_lit 2731864844990)),(.ofNat (nat_lit 2731864877001)),true⟩,⟨(.ofNat (nat_lit 645002581648)),(.ofNat (nat_lit 645002613659)),true⟩,⟨(.ofNat (nat_lit 854417205139)),(.ofNat (nat_lit 854417237149)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 113813837399669)),(.ofNat (nat_lit 113813837592929)),true⟩,⟨(.ofNat (nat_lit 32505397252395)),(.ofNat (nat_lit 32505397328608)),true⟩,⟨(.ofNat (nat_lit 7155456506816)),(.ofNat (nat_lit 7155456548150)),true⟩,⟨(.ofNat (nat_lit 9434021240928)),(.ofNat (nat_lit 9434021285205)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 56816602839755598497)),(.ofNat (nat_lit 56816602839755601217)),true⟩⟩

theorem page510 : Span 5100 5110 list510 total510 :=
  ⟨.link (by decide +kernel) Page510.sums5100 <|
    .link (by decide +kernel) Page510.sums5101 <|
    .link (by decide +kernel) Page510.sums5102 <|
    .link (by decide +kernel) Page510.sums5103 <|
    .link (by decide +kernel) Page510.sums5104 <|
    .link (by decide +kernel) Page510.sums5105 <|
    .link (by decide +kernel) Page510.sums5106 <|
    .link (by decide +kernel) Page510.sums5107 <|
    .link (by decide +kernel) Page510.sums5108 <|
    .link (by decide +kernel) Page510.sums5109 <| .nil 5110,
    by decide +kernel⟩

noncomputable def list514 : List Wide := [Page514.cells5140]

noncomputable def total514 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 780399076)),(.ofNat (nat_lit 780401637)),true⟩,⟨(.ofNat (nat_lit 2450141523)),(.ofNat (nat_lit 2450144084)),true⟩,⟨(.ofNat (nat_lit 338167095453488)),(.ofNat (nat_lit 338167095456050)),true⟩,⟨(.ofNat (nat_lit 117587796894038)),(.ofNat (nat_lit 117587796896599)),true⟩,⟨(.ofNat (nat_lit 25263641175826)),(.ofNat (nat_lit 25263641178387)),true⟩,⟨(.ofNat (nat_lit 42393749150522)),(.ofNat (nat_lit 42393749153083)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,⟨(.ofNat (nat_lit 6875548224710918)),(.ofNat (nat_lit 6875548231129384)),true⟩,⟨(.ofNat (nat_lit 2394350525296797)),(.ofNat (nat_lit 2394350527655230)),true⟩,⟨(.ofNat (nat_lit 513832849549179)),(.ofNat (nat_lit 513832850083443)),true⟩,⟨(.ofNat (nat_lit 858701452906861)),(.ofNat (nat_lit 858701453774860)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 171172587)),(.ofNat (nat_lit 171175149)),true⟩,⟨(.ofNat (nat_lit 442798151)),(.ofNat (nat_lit 442800712)),true⟩,⟨(.ofNat (nat_lit 8396199286616)),(.ofNat (nat_lit 8396199289177)),true⟩,⟨(.ofNat (nat_lit 2532072242808)),(.ofNat (nat_lit 2532072245369)),true⟩,⟨(.ofNat (nat_lit 587615109012)),(.ofNat (nat_lit 587615111573)),true⟩,⟨(.ofNat (nat_lit 768134500779)),(.ofNat (nat_lit 768134503340)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,⟨(.ofNat (nat_lit 129063703168601)),(.ofNat (nat_lit 129063703379069)),true⟩,⟨(.ofNat (nat_lit 36425334851899)),(.ofNat (nat_lit 36425334911195)),true⟩,⟨(.ofNat (nat_lit 7881122945341)),(.ofNat (nat_lit 7881122959749)),true⟩,⟨(.ofNat (nat_lit 10301128886154)),(.ofNat (nat_lit 10301128904199)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 6175399062016317551)),(.ofNat (nat_lit 6175399062016317768)),true⟩⟩

theorem page514 : Span 5140 5141 list514 total514 :=
  ⟨.link (by decide +kernel) Page514.sums5140 <| .nil 5141,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

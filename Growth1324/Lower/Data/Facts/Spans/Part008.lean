module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part344
public import Growth1324.Lower.Data.Facts.Slope.Part348
public import Growth1324.Lower.Data.Facts.Slope.Part352
public import Growth1324.Lower.Data.Facts.Slope.Part356
public import Growth1324.Lower.Data.Facts.Slope.Part360
public import Growth1324.Lower.Data.Facts.Slope.Part364
public import Growth1324.Lower.Data.Facts.Slope.Part368
public import Growth1324.Lower.Data.Facts.Slope.Part372
public import Growth1324.Lower.Data.Facts.Slope.Part376
public import Growth1324.Lower.Data.Facts.Slope.Part380
public import Growth1324.Lower.Data.Facts.Slope.Part384
public import Growth1324.Lower.Data.Facts.Slope.Part388
public import Growth1324.Lower.Data.Facts.Slope.Part392
public import Growth1324.Lower.Data.Facts.Slope.Part396
public import Growth1324.Lower.Data.Facts.Slope.Part400
public import Growth1324.Lower.Data.Facts.Slope.Part404
public import Growth1324.Lower.Data.Facts.Slope.Part408
public import Growth1324.Lower.Data.Facts.Slope.Part412
public import Growth1324.Lower.Data.Facts.Slope.Part416
public import Growth1324.Lower.Data.Facts.Slope.Part420
public import Growth1324.Lower.Data.Facts.Slope.Part424
public import Growth1324.Lower.Data.Facts.Slope.Part428
public import Growth1324.Lower.Data.Facts.Slope.Part432
public import Growth1324.Lower.Data.Facts.Slope.Part436
public import Growth1324.Lower.Data.Facts.Slope.Part440
public import Growth1324.Lower.Data.Facts.Slope.Part444
public import Growth1324.Lower.Data.Facts.Slope.Part448
public import Growth1324.Lower.Data.Facts.Slope.Part452
public import Growth1324.Lower.Data.Facts.Slope.Part456
public import Growth1324.Lower.Data.Facts.Slope.Part460
public import Growth1324.Lower.Data.Facts.Slope.Part464
public import Growth1324.Lower.Data.Facts.Slope.Part468
public import Growth1324.Lower.Data.Facts.Slope.Part472
public import Growth1324.Lower.Data.Facts.Slope.Part476
public import Growth1324.Lower.Data.Facts.Slope.Part480
public import Growth1324.Lower.Data.Facts.Slope.Part484
public import Growth1324.Lower.Data.Facts.Slope.Part488
public import Growth1324.Lower.Data.Facts.Slope.Part492
public import Growth1324.Lower.Data.Facts.Slope.Part496
public import Growth1324.Lower.Data.Facts.Slope.Part500
public import Growth1324.Lower.Data.Facts.Slope.Part504
public import Growth1324.Lower.Data.Facts.Slope.Part508
public import Growth1324.Lower.Data.Facts.Slope.Part512

/-! # Spans of 43 pages, 344 to 512

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list344 : List Wide := [Page344.cells3440,Page344.cells3441,Page344.cells3442,Page344.cells3443,Page344.cells3444,Page344.cells3445,Page344.cells3446,Page344.cells3447,Page344.cells3448,Page344.cells3449]

noncomputable def total344 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10604956206)),(.ofNat (nat_lit 10604988218)),true⟩,⟨(.ofNat (nat_lit 28053607478)),(.ofNat (nat_lit 28053639490)),true⟩,⟨(.ofNat (nat_lit 95197450058172)),(.ofNat (nat_lit 95197450090184)),true⟩,⟨(.ofNat (nat_lit 34561543654397)),(.ofNat (nat_lit 34561543686411)),true⟩,⟨(.ofNat (nat_lit 7695381955149)),(.ofNat (nat_lit 7695381987159)),true⟩,⟨(.ofNat (nat_lit 13388038125504)),(.ofNat (nat_lit 13388038157516)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 924596316834332)),(.ofNat (nat_lit 924596317424540)),true⟩,⟨(.ofNat (nat_lit 337438687026402)),(.ofNat (nat_lit 337438687297537)),true⟩,⟨(.ofNat (nat_lit 75301057981155)),(.ofNat (nat_lit 75301058073370)),true⟩,⟨(.ofNat (nat_lit 128433490181330)),(.ofNat (nat_lit 128433490309736)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 44993964)),(.ofNat (nat_lit 45025974)),true⟩,⟨(.ofNat (nat_lit 108456921)),(.ofNat (nat_lit 108488931)),true⟩,⟨(.ofNat (nat_lit 76759276657)),(.ofNat (nat_lit 76759308667)),true⟩,⟨(.ofNat (nat_lit 35255693493)),(.ofNat (nat_lit 35255725503)),true⟩,⟨(.ofNat (nat_lit 8616632876)),(.ofNat (nat_lit 8616664886)),true⟩,⟨(.ofNat (nat_lit 16833556158)),(.ofNat (nat_lit 16833588168)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 683687201414)),(.ofNat (nat_lit 683687233740)),true⟩,⟨(.ofNat (nat_lit 298284103622)),(.ofNat (nat_lit 298284135779)),true⟩,⟨(.ofNat (nat_lit 71261985787)),(.ofNat (nat_lit 71262017831)),true⟩,⟨(.ofNat (nat_lit 134589473642)),(.ofNat (nat_lit 134589505719)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 179532563497626740126)),(.ofNat (nat_lit 179532563497626742847)),true⟩⟩

theorem page344 : Span 3440 3450 list344 total344 :=
  ⟨.link (by decide +kernel) Page344.sums3440 <|
    .link (by decide +kernel) Page344.sums3441 <|
    .link (by decide +kernel) Page344.sums3442 <|
    .link (by decide +kernel) Page344.sums3443 <|
    .link (by decide +kernel) Page344.sums3444 <|
    .link (by decide +kernel) Page344.sums3445 <|
    .link (by decide +kernel) Page344.sums3446 <|
    .link (by decide +kernel) Page344.sums3447 <|
    .link (by decide +kernel) Page344.sums3448 <|
    .link (by decide +kernel) Page344.sums3449 <| .nil 3450,
    by decide +kernel⟩

noncomputable def list348 : List Wide := [Page348.cells3480,Page348.cells3481,Page348.cells3482,Page348.cells3483,Page348.cells3484,Page348.cells3485,Page348.cells3486,Page348.cells3487,Page348.cells3488,Page348.cells3489]

noncomputable def total348 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10187711207)),(.ofNat (nat_lit 10187743219)),true⟩,⟨(.ofNat (nat_lit 26928474618)),(.ofNat (nat_lit 26928506630)),true⟩,⟨(.ofNat (nat_lit 100093653147215)),(.ofNat (nat_lit 100093653179226)),true⟩,⟨(.ofNat (nat_lit 36051913849991)),(.ofNat (nat_lit 36051913882002)),true⟩,⟨(.ofNat (nat_lit 8100365027207)),(.ofNat (nat_lit 8100365059217)),true⟩,⟨(.ofNat (nat_lit 13807792489577)),(.ofNat (nat_lit 13807792521590)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 970810721280744)),(.ofNat (nat_lit 970810721896687)),true⟩,⟨(.ofNat (nat_lit 352370929546696)),(.ofNat (nat_lit 352370929828283)),true⟩,⟨(.ofNat (nat_lit 79166744910329)),(.ofNat (nat_lit 79166745005458)),true⟩,⟨(.ofNat (nat_lit 133106979774618)),(.ofNat (nat_lit 133106979906887)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 88191765)),(.ofNat (nat_lit 88223775)),true⟩,⟨(.ofNat (nat_lit 212419002)),(.ofNat (nat_lit 212451013)),true⟩,⟨(.ofNat (nat_lit 203608066988)),(.ofNat (nat_lit 203608098998)),true⟩,⟨(.ofNat (nat_lit 91224896522)),(.ofNat (nat_lit 91224928532)),true⟩,⟨(.ofNat (nat_lit 23119347180)),(.ofNat (nat_lit 23119379190)),true⟩,⟨(.ofNat (nat_lit 42063536403)),(.ofNat (nat_lit 42063568413)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1946791708936)),(.ofNat (nat_lit 1946791741957)),true⟩,⟨(.ofNat (nat_lit 831961808572)),(.ofNat (nat_lit 831961841033)),true⟩,⟨(.ofNat (nat_lit 206129913759)),(.ofNat (nat_lit 206129945881)),true⟩,⟨(.ofNat (nat_lit 363507478474)),(.ofNat (nat_lit 363507510687)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 172772146335788279891)),(.ofNat (nat_lit 172772146335788282611)),true⟩⟩

theorem page348 : Span 3480 3490 list348 total348 :=
  ⟨.link (by decide +kernel) Page348.sums3480 <|
    .link (by decide +kernel) Page348.sums3481 <|
    .link (by decide +kernel) Page348.sums3482 <|
    .link (by decide +kernel) Page348.sums3483 <|
    .link (by decide +kernel) Page348.sums3484 <|
    .link (by decide +kernel) Page348.sums3485 <|
    .link (by decide +kernel) Page348.sums3486 <|
    .link (by decide +kernel) Page348.sums3487 <|
    .link (by decide +kernel) Page348.sums3488 <|
    .link (by decide +kernel) Page348.sums3489 <| .nil 3490,
    by decide +kernel⟩

noncomputable def list352 : List Wide := [Page352.cells3520,Page352.cells3521,Page352.cells3522,Page352.cells3523,Page352.cells3524,Page352.cells3525,Page352.cells3526,Page352.cells3527,Page352.cells3528,Page352.cells3529]

noncomputable def total352 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13418207847)),(.ofNat (nat_lit 13418239858)),true⟩,⟨(.ofNat (nat_lit 35367379464)),(.ofNat (nat_lit 35367411476)),true⟩,⟨(.ofNat (nat_lit 130657212445499)),(.ofNat (nat_lit 130657212477511)),true⟩,⟨(.ofNat (nat_lit 47234512864253)),(.ofNat (nat_lit 47234512896264)),true⟩,⟨(.ofNat (nat_lit 10518618346182)),(.ofNat (nat_lit 10518618378195)),true⟩,⟨(.ofNat (nat_lit 18103698498985)),(.ofNat (nat_lit 18103698531000)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1295946675207857)),(.ofNat (nat_lit 1295946676040889)),true⟩,⟨(.ofNat (nat_lit 471196245344623)),(.ofNat (nat_lit 471196245716251)),true⟩,⟨(.ofNat (nat_lit 104998628409445)),(.ofNat (nat_lit 104998628526481)),true⟩,⟨(.ofNat (nat_lit 177891230430268)),(.ofNat (nat_lit 177891230598066)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 142432938)),(.ofNat (nat_lit 142464948)),true⟩,⟨(.ofNat (nat_lit 344230809)),(.ofNat (nat_lit 344262819)),true⟩,⟨(.ofNat (nat_lit 512826204009)),(.ofNat (nat_lit 512826236019)),true⟩,⟨(.ofNat (nat_lit 236002448315)),(.ofNat (nat_lit 236002480325)),true⟩,⟨(.ofNat (nat_lit 56196045487)),(.ofNat (nat_lit 56196077497)),true⟩,⟨(.ofNat (nat_lit 105195846843)),(.ofNat (nat_lit 105195878853)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5474941487396)),(.ofNat (nat_lit 5474941522705)),true⟩,⟨(.ofNat (nat_lit 2411939091152)),(.ofNat (nat_lit 2411939124657)),true⟩,⟨(.ofNat (nat_lit 561142904247)),(.ofNat (nat_lit 561142936606)),true⟩,⟨(.ofNat (nat_lit 1023441136263)),(.ofNat (nat_lit 1023441168913)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 207367605701110684259)),(.ofNat (nat_lit 207367605701110686980)),true⟩⟩

theorem page352 : Span 3520 3530 list352 total352 :=
  ⟨.link (by decide +kernel) Page352.sums3520 <|
    .link (by decide +kernel) Page352.sums3521 <|
    .link (by decide +kernel) Page352.sums3522 <|
    .link (by decide +kernel) Page352.sums3523 <|
    .link (by decide +kernel) Page352.sums3524 <|
    .link (by decide +kernel) Page352.sums3525 <|
    .link (by decide +kernel) Page352.sums3526 <|
    .link (by decide +kernel) Page352.sums3527 <|
    .link (by decide +kernel) Page352.sums3528 <|
    .link (by decide +kernel) Page352.sums3529 <| .nil 3530,
    by decide +kernel⟩

noncomputable def list356 : List Wide := [Page356.cells3560,Page356.cells3561,Page356.cells3562,Page356.cells3563,Page356.cells3564,Page356.cells3565,Page356.cells3566,Page356.cells3567,Page356.cells3568,Page356.cells3569]

noncomputable def total356 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 20300287834)),(.ofNat (nat_lit 20300319847)),true⟩,⟨(.ofNat (nat_lit 53776653494)),(.ofNat (nat_lit 53776685507)),true⟩,⟨(.ofNat (nat_lit 202431676640651)),(.ofNat (nat_lit 202431676672662)),true⟩,⟨(.ofNat (nat_lit 73672028074931)),(.ofNat (nat_lit 73672028106945)),true⟩,⟨(.ofNat (nat_lit 16404810602816)),(.ofNat (nat_lit 16404810634828)),true⟩,⟨(.ofNat (nat_lit 28372322190652)),(.ofNat (nat_lit 28372322222665)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1992230209700350)),(.ofNat (nat_lit 1992230210938566)),true⟩,⟨(.ofNat (nat_lit 727551143288200)),(.ofNat (nat_lit 727551143835590)),true⟩,⟨(.ofNat (nat_lit 162211358949288)),(.ofNat (nat_lit 162211359110846)),true⟩,⟨(.ofNat (nat_lit 275491692737890)),(.ofNat (nat_lit 275491692976687)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 181692721)),(.ofNat (nat_lit 181724732)),true⟩,⟨(.ofNat (nat_lit 438873652)),(.ofNat (nat_lit 438905662)),true⟩,⟨(.ofNat (nat_lit 332372582295)),(.ofNat (nat_lit 332372614305)),true⟩,⟨(.ofNat (nat_lit 153372077200)),(.ofNat (nat_lit 153372109210)),true⟩,⟨(.ofNat (nat_lit 37423380627)),(.ofNat (nat_lit 37423412637)),true⟩,⟨(.ofNat (nat_lit 70404079168)),(.ofNat (nat_lit 70404111178)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2990645067547)),(.ofNat (nat_lit 2990645100978)),true⟩,⟨(.ofNat (nat_lit 1308646240659)),(.ofNat (nat_lit 1308646273314)),true⟩,⟨(.ofNat (nat_lit 312371618703)),(.ofNat (nat_lit 312371650871)),true⟩,⟨(.ofNat (nat_lit 567223504705)),(.ofNat (nat_lit 567223536999)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 263693813822920868926)),(.ofNat (nat_lit 263693813822920871646)),true⟩⟩

theorem page356 : Span 3560 3570 list356 total356 :=
  ⟨.link (by decide +kernel) Page356.sums3560 <|
    .link (by decide +kernel) Page356.sums3561 <|
    .link (by decide +kernel) Page356.sums3562 <|
    .link (by decide +kernel) Page356.sums3563 <|
    .link (by decide +kernel) Page356.sums3564 <|
    .link (by decide +kernel) Page356.sums3565 <|
    .link (by decide +kernel) Page356.sums3566 <|
    .link (by decide +kernel) Page356.sums3567 <|
    .link (by decide +kernel) Page356.sums3568 <|
    .link (by decide +kernel) Page356.sums3569 <| .nil 3570,
    by decide +kernel⟩

noncomputable def list360 : List Wide := [Page360.cells3600,Page360.cells3601,Page360.cells3602,Page360.cells3603,Page360.cells3604,Page360.cells3605,Page360.cells3606,Page360.cells3607,Page360.cells3608,Page360.cells3609]

noncomputable def total360 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13893171556)),(.ofNat (nat_lit 13893203567)),true⟩,⟨(.ofNat (nat_lit 37264628750)),(.ofNat (nat_lit 37264660762)),true⟩,⟨(.ofNat (nat_lit 222211735630316)),(.ofNat (nat_lit 222211735662328)),true⟩,⟨(.ofNat (nat_lit 80356861255457)),(.ofNat (nat_lit 80356861287468)),true⟩,⟨(.ofNat (nat_lit 17611237208598)),(.ofNat (nat_lit 17611237240610)),true⟩,⟨(.ofNat (nat_lit 30550537752065)),(.ofNat (nat_lit 30550537784078)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2589921474113426)),(.ofNat (nat_lit 2589921475913447)),true⟩,⟨(.ofNat (nat_lit 936033678864319)),(.ofNat (nat_lit 936033679617069)),true⟩,⟨(.ofNat (nat_lit 205202200940958)),(.ofNat (nat_lit 205202201147622)),true⟩,⟨(.ofNat (nat_lit 349585257631592)),(.ofNat (nat_lit 349585257945580)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 585143178)),(.ofNat (nat_lit 585175188)),true⟩,⟨(.ofNat (nat_lit 1418357801)),(.ofNat (nat_lit 1418389811)),true⟩,⟨(.ofNat (nat_lit 2943826025220)),(.ofNat (nat_lit 2943826057232)),true⟩,⟨(.ofNat (nat_lit 1372258383035)),(.ofNat (nat_lit 1372258415045)),true⟩,⟨(.ofNat (nat_lit 293510416267)),(.ofNat (nat_lit 293510448278)),true⟩,⟨(.ofNat (nat_lit 581029349379)),(.ofNat (nat_lit 581029381390)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 32530952449032)),(.ofNat (nat_lit 32530952502074)),true⟩,⟨(.ofNat (nat_lit 14505528470502)),(.ofNat (nat_lit 14505528512063)),true⟩,⟨(.ofNat (nat_lit 3015815056808)),(.ofNat (nat_lit 3015815090793)),true⟩,⟨(.ofNat (nat_lit 5855786753395)),(.ofNat (nat_lit 5855786789256)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 172778197826385915836)),(.ofNat (nat_lit 172778197826385918556)),true⟩⟩

theorem page360 : Span 3600 3610 list360 total360 :=
  ⟨.link (by decide +kernel) Page360.sums3600 <|
    .link (by decide +kernel) Page360.sums3601 <|
    .link (by decide +kernel) Page360.sums3602 <|
    .link (by decide +kernel) Page360.sums3603 <|
    .link (by decide +kernel) Page360.sums3604 <|
    .link (by decide +kernel) Page360.sums3605 <|
    .link (by decide +kernel) Page360.sums3606 <|
    .link (by decide +kernel) Page360.sums3607 <|
    .link (by decide +kernel) Page360.sums3608 <|
    .link (by decide +kernel) Page360.sums3609 <| .nil 3610,
    by decide +kernel⟩

noncomputable def list364 : List Wide := [Page364.cells3640,Page364.cells3641,Page364.cells3642,Page364.cells3643,Page364.cells3644,Page364.cells3645,Page364.cells3646,Page364.cells3647,Page364.cells3648,Page364.cells3649]

noncomputable def total364 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15920506497)),(.ofNat (nat_lit 15920538508)),true⟩,⟨(.ofNat (nat_lit 41760096325)),(.ofNat (nat_lit 41760128340)),true⟩,⟨(.ofNat (nat_lit 153592745055483)),(.ofNat (nat_lit 153592745087493)),true⟩,⟨(.ofNat (nat_lit 54949096353406)),(.ofNat (nat_lit 54949096385420)),true⟩,⟨(.ofNat (nat_lit 12423852222124)),(.ofNat (nat_lit 12423852254136)),true⟩,⟨(.ofNat (nat_lit 20798445096023)),(.ofNat (nat_lit 20798445128034)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1429327214546854)),(.ofNat (nat_lit 1429327215426362)),true⟩,⟨(.ofNat (nat_lit 517164559674487)),(.ofNat (nat_lit 517164560070795)),true⟩,⟨(.ofNat (nat_lit 116802831822139)),(.ofNat (nat_lit 116802831946938)),true⟩,⟨(.ofNat (nat_lit 194054279183602)),(.ofNat (nat_lit 194054279361810)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 73346237)),(.ofNat (nat_lit 73378247)),true⟩,⟨(.ofNat (nat_lit 177099149)),(.ofNat (nat_lit 177131159)),true⟩,⟨(.ofNat (nat_lit 183129880939)),(.ofNat (nat_lit 183129912949)),true⟩,⟨(.ofNat (nat_lit 79785939314)),(.ofNat (nat_lit 79785971324)),true⟩,⟨(.ofNat (nat_lit 21158026996)),(.ofNat (nat_lit 21158059006)),true⟩,⟨(.ofNat (nat_lit 35394560328)),(.ofNat (nat_lit 35394592338)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1702333993195)),(.ofNat (nat_lit 1702334026047)),true⟩,⟨(.ofNat (nat_lit 706222838775)),(.ofNat (nat_lit 706222871149)),true⟩,⟨(.ofNat (nat_lit 182977376570)),(.ofNat (nat_lit 182977408675)),true⟩,⟨(.ofNat (nat_lit 296629975756)),(.ofNat (nat_lit 296630007922)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 235653147090784791771)),(.ofNat (nat_lit 235653147090784794491)),true⟩⟩

theorem page364 : Span 3640 3650 list364 total364 :=
  ⟨.link (by decide +kernel) Page364.sums3640 <|
    .link (by decide +kernel) Page364.sums3641 <|
    .link (by decide +kernel) Page364.sums3642 <|
    .link (by decide +kernel) Page364.sums3643 <|
    .link (by decide +kernel) Page364.sums3644 <|
    .link (by decide +kernel) Page364.sums3645 <|
    .link (by decide +kernel) Page364.sums3646 <|
    .link (by decide +kernel) Page364.sums3647 <|
    .link (by decide +kernel) Page364.sums3648 <|
    .link (by decide +kernel) Page364.sums3649 <| .nil 3650,
    by decide +kernel⟩

noncomputable def list368 : List Wide := [Page368.cells3680,Page368.cells3681,Page368.cells3682,Page368.cells3683,Page368.cells3684,Page368.cells3685,Page368.cells3686,Page368.cells3687,Page368.cells3688,Page368.cells3689]

noncomputable def total368 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17502425750)),(.ofNat (nat_lit 17502457762)),true⟩,⟨(.ofNat (nat_lit 45903747017)),(.ofNat (nat_lit 45903779029)),true⟩,⟨(.ofNat (nat_lit 191433053569919)),(.ofNat (nat_lit 191433053601931)),true⟩,⟨(.ofNat (nat_lit 68293417514369)),(.ofNat (nat_lit 68293417546382)),true⟩,⟨(.ofNat (nat_lit 15372084677188)),(.ofNat (nat_lit 15372084709200)),true⟩,⟨(.ofNat (nat_lit 25685498163165)),(.ofNat (nat_lit 25685498195177)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1874727462339761)),(.ofNat (nat_lit 1874727463534473)),true⟩,⟨(.ofNat (nat_lit 676031618305747)),(.ofNat (nat_lit 676031618828705)),true⟩,⟨(.ofNat (nat_lit 151751810408666)),(.ofNat (nat_lit 151751810564030)),true⟩,⟨(.ofNat (nat_lit 252273953799187)),(.ofNat (nat_lit 252273954026344)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 339417696)),(.ofNat (nat_lit 339449706)),true⟩,⟨(.ofNat (nat_lit 819259150)),(.ofNat (nat_lit 819291161)),true⟩,⟨(.ofNat (nat_lit 1265321337424)),(.ofNat (nat_lit 1265321369436)),true⟩,⟨(.ofNat (nat_lit 568298130652)),(.ofNat (nat_lit 568298162663)),true⟩,⟨(.ofNat (nat_lit 141687894953)),(.ofNat (nat_lit 141687926963)),true⟩,⟨(.ofNat (nat_lit 247512774882)),(.ofNat (nat_lit 247512806892)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13099681523903)),(.ofNat (nat_lit 13099681563605)),true⟩,⟨(.ofNat (nat_lit 5625368567190)),(.ofNat (nat_lit 5625368602602)),true⟩,⟨(.ofNat (nat_lit 1370106081925)),(.ofNat (nat_lit 1370106114770)),true⟩,⟨(.ofNat (nat_lit 2332274496895)),(.ofNat (nat_lit 2332274530331)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 246936980530476771487)),(.ofNat (nat_lit 246936980530476774208)),true⟩⟩

theorem page368 : Span 3680 3690 list368 total368 :=
  ⟨.link (by decide +kernel) Page368.sums3680 <|
    .link (by decide +kernel) Page368.sums3681 <|
    .link (by decide +kernel) Page368.sums3682 <|
    .link (by decide +kernel) Page368.sums3683 <|
    .link (by decide +kernel) Page368.sums3684 <|
    .link (by decide +kernel) Page368.sums3685 <|
    .link (by decide +kernel) Page368.sums3686 <|
    .link (by decide +kernel) Page368.sums3687 <|
    .link (by decide +kernel) Page368.sums3688 <|
    .link (by decide +kernel) Page368.sums3689 <| .nil 3690,
    by decide +kernel⟩

noncomputable def list372 : List Wide := [Page372.cells3720,Page372.cells3721,Page372.cells3722,Page372.cells3723,Page372.cells3724,Page372.cells3725,Page372.cells3726,Page372.cells3727,Page372.cells3728,Page372.cells3729]

noncomputable def total372 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19758540641)),(.ofNat (nat_lit 19758572653)),true⟩,⟨(.ofNat (nat_lit 50554466493)),(.ofNat (nat_lit 50554498506)),true⟩,⟨(.ofNat (nat_lit 162515729825731)),(.ofNat (nat_lit 162515729857743)),true⟩,⟨(.ofNat (nat_lit 56774248145263)),(.ofNat (nat_lit 56774248177273)),true⟩,⟨(.ofNat (nat_lit 12983480346983)),(.ofNat (nat_lit 12983480378994)),true⟩,⟨(.ofNat (nat_lit 20748556780747)),(.ofNat (nat_lit 20748556812759)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1147023102020740)),(.ofNat (nat_lit 1147023102649784)),true⟩,⟨(.ofNat (nat_lit 412356576114560)),(.ofNat (nat_lit 412356576420823)),true⟩,⟨(.ofNat (nat_lit 95028993555121)),(.ofNat (nat_lit 95028993660313)),true⟩,⟨(.ofNat (nat_lit 152440154138394)),(.ofNat (nat_lit 152440154282511)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3985)),(.ofNat (nat_lit 35995)),true⟩,⟨(.ofNat (nat_lit 44647)),(.ofNat (nat_lit 76657)),true⟩,⟨(.ofNat (nat_lit 629312948)),(.ofNat (nat_lit 629344958)),true⟩,⟨(.ofNat (nat_lit 243534739)),(.ofNat (nat_lit 243566749)),true⟩,⟨(.ofNat (nat_lit 68945172)),(.ofNat (nat_lit 68977182)),true⟩,⟨(.ofNat (nat_lit 99668436)),(.ofNat (nat_lit 99700446)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7145461736)),(.ofNat (nat_lit 7145493749)),true⟩,⟨(.ofNat (nat_lit 2687448845)),(.ofNat (nat_lit 2687480856)),true⟩,⟨(.ofNat (nat_lit 744823197)),(.ofNat (nat_lit 744855207)),true⟩,⟨(.ofNat (nat_lit 1061477413)),(.ofNat (nat_lit 1061509423)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 305038557031696826534)),(.ofNat (nat_lit 305038557031696829254)),true⟩⟩

theorem page372 : Span 3720 3730 list372 total372 :=
  ⟨.link (by decide +kernel) Page372.sums3720 <|
    .link (by decide +kernel) Page372.sums3721 <|
    .link (by decide +kernel) Page372.sums3722 <|
    .link (by decide +kernel) Page372.sums3723 <|
    .link (by decide +kernel) Page372.sums3724 <|
    .link (by decide +kernel) Page372.sums3725 <|
    .link (by decide +kernel) Page372.sums3726 <|
    .link (by decide +kernel) Page372.sums3727 <|
    .link (by decide +kernel) Page372.sums3728 <|
    .link (by decide +kernel) Page372.sums3729 <| .nil 3730,
    by decide +kernel⟩

noncomputable def list376 : List Wide := [Page376.cells3760,Page376.cells3761,Page376.cells3762,Page376.cells3763,Page376.cells3764,Page376.cells3765,Page376.cells3766,Page376.cells3767,Page376.cells3768,Page376.cells3769]

noncomputable def total376 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18494803173)),(.ofNat (nat_lit 18494835188)),true⟩,⟨(.ofNat (nat_lit 48960265787)),(.ofNat (nat_lit 48960297799)),true⟩,⟨(.ofNat (nat_lit 181967463640709)),(.ofNat (nat_lit 181967463672722)),true⟩,⟨(.ofNat (nat_lit 66089266860360)),(.ofNat (nat_lit 66089266892374)),true⟩,⟨(.ofNat (nat_lit 14872071756527)),(.ofNat (nat_lit 14872071788539)),true⟩,⟨(.ofNat (nat_lit 25327667740032)),(.ofNat (nat_lit 25327667772043)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1758696228928759)),(.ofNat (nat_lit 1758696230012124)),true⟩,⟨(.ofNat (nat_lit 641411356006037)),(.ofNat (nat_lit 641411356488992)),true⟩,⟨(.ofNat (nat_lit 144161203676071)),(.ofNat (nat_lit 144161203822194)),true⟩,⟨(.ofNat (nat_lit 242023547257267)),(.ofNat (nat_lit 242023547470127)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 158212082)),(.ofNat (nat_lit 158244092)),true⟩,⟨(.ofNat (nat_lit 383534464)),(.ofNat (nat_lit 383566474)),true⟩,⟨(.ofNat (nat_lit 429253771275)),(.ofNat (nat_lit 429253803285)),true⟩,⟨(.ofNat (nat_lit 191966436258)),(.ofNat (nat_lit 191966468269)),true⟩,⟨(.ofNat (nat_lit 49548339595)),(.ofNat (nat_lit 49548371606)),true⟩,⟨(.ofNat (nat_lit 84745038353)),(.ofNat (nat_lit 84745070363)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4162285758629)),(.ofNat (nat_lit 4162285792810)),true⟩,⟨(.ofNat (nat_lit 1771638774558)),(.ofNat (nat_lit 1771638807523)),true⟩,⟨(.ofNat (nat_lit 447590669471)),(.ofNat (nat_lit 447590701725)),true⟩,⟨(.ofNat (nat_lit 740417748338)),(.ofNat (nat_lit 740417780754)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 238566700462578467324)),(.ofNat (nat_lit 238566700462578470044)),true⟩⟩

theorem page376 : Span 3760 3770 list376 total376 :=
  ⟨.link (by decide +kernel) Page376.sums3760 <|
    .link (by decide +kernel) Page376.sums3761 <|
    .link (by decide +kernel) Page376.sums3762 <|
    .link (by decide +kernel) Page376.sums3763 <|
    .link (by decide +kernel) Page376.sums3764 <|
    .link (by decide +kernel) Page376.sums3765 <|
    .link (by decide +kernel) Page376.sums3766 <|
    .link (by decide +kernel) Page376.sums3767 <|
    .link (by decide +kernel) Page376.sums3768 <|
    .link (by decide +kernel) Page376.sums3769 <| .nil 3770,
    by decide +kernel⟩

noncomputable def list380 : List Wide := [Page380.cells3800,Page380.cells3801,Page380.cells3802,Page380.cells3803,Page380.cells3804,Page380.cells3805,Page380.cells3806,Page380.cells3807,Page380.cells3808,Page380.cells3809]

noncomputable def total380 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17859751032)),(.ofNat (nat_lit 17859783042)),true⟩,⟨(.ofNat (nat_lit 48495759397)),(.ofNat (nat_lit 48495791408)),true⟩,⟨(.ofNat (nat_lit 356147518906625)),(.ofNat (nat_lit 356147518938636)),true⟩,⟨(.ofNat (nat_lit 128944101439418)),(.ofNat (nat_lit 128944101471430)),true⟩,⟨(.ofNat (nat_lit 28316223160293)),(.ofNat (nat_lit 28316223192305)),true⟩,⟨(.ofNat (nat_lit 48854298845122)),(.ofNat (nat_lit 48854298877134)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4267976267902604)),(.ofNat (nat_lit 4267976270869164)),true⟩,⟨(.ofNat (nat_lit 1541135405349819)),(.ofNat (nat_lit 1541135406572586)),true⟩,⟨(.ofNat (nat_lit 338373721495249)),(.ofNat (nat_lit 338373721815536)),true⟩,⟨(.ofNat (nat_lit 573646914481923)),(.ofNat (nat_lit 573646914978023)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1331594652)),(.ofNat (nat_lit 1331626663)),true⟩,⟨(.ofNat (nat_lit 3222047340)),(.ofNat (nat_lit 3222079350)),true⟩,⟨(.ofNat (nat_lit 5970958568748)),(.ofNat (nat_lit 5970958600758)),true⟩,⟨(.ofNat (nat_lit 2701519952199)),(.ofNat (nat_lit 2701519984209)),true⟩,⟨(.ofNat (nat_lit 632940865001)),(.ofNat (nat_lit 632940897011)),true⟩,⟨(.ofNat (nat_lit 1124381601374)),(.ofNat (nat_lit 1124381633386)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 63120400661811)),(.ofNat (nat_lit 63120400732805)),true⟩,⟨(.ofNat (nat_lit 27268728105870)),(.ofNat (nat_lit 27268728155055)),true⟩,⟨(.ofNat (nat_lit 6223152592601)),(.ofNat (nat_lit 6223152628529)),true⟩,⟨(.ofNat (nat_lit 10792515578956)),(.ofNat (nat_lit 10792515617765)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 158431655629697931622)),(.ofNat (nat_lit 158431655629697934342)),true⟩⟩

theorem page380 : Span 3800 3810 list380 total380 :=
  ⟨.link (by decide +kernel) Page380.sums3800 <|
    .link (by decide +kernel) Page380.sums3801 <|
    .link (by decide +kernel) Page380.sums3802 <|
    .link (by decide +kernel) Page380.sums3803 <|
    .link (by decide +kernel) Page380.sums3804 <|
    .link (by decide +kernel) Page380.sums3805 <|
    .link (by decide +kernel) Page380.sums3806 <|
    .link (by decide +kernel) Page380.sums3807 <|
    .link (by decide +kernel) Page380.sums3808 <|
    .link (by decide +kernel) Page380.sums3809 <| .nil 3810,
    by decide +kernel⟩

noncomputable def list384 : List Wide := [Page384.cells3840,Page384.cells3841,Page384.cells3842,Page384.cells3843,Page384.cells3844,Page384.cells3845,Page384.cells3846,Page384.cells3847,Page384.cells3848,Page384.cells3849]

noncomputable def total384 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13685720812)),(.ofNat (nat_lit 13685752823)),true⟩,⟨(.ofNat (nat_lit 37260034804)),(.ofNat (nat_lit 37260066814)),true⟩,⟨(.ofNat (nat_lit 257057259640806)),(.ofNat (nat_lit 257057259672818)),true⟩,⟨(.ofNat (nat_lit 93540192419820)),(.ofNat (nat_lit 93540192451833)),true⟩,⟨(.ofNat (nat_lit 20204615357102)),(.ofNat (nat_lit 20204615389114)),true⟩,⟨(.ofNat (nat_lit 35604991275711)),(.ofNat (nat_lit 35604991307722)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3071872124471002)),(.ofNat (nat_lit 3071872126634046)),true⟩,⟨(.ofNat (nat_lit 1112842445264626)),(.ofNat (nat_lit 1112842446162845)),true⟩,⟨(.ofNat (nat_lit 241603572120491)),(.ofNat (nat_lit 241603572360656)),true⟩,⟨(.ofNat (nat_lit 415339547932795)),(.ofNat (nat_lit 415339548302607)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 667941308)),(.ofNat (nat_lit 667973319)),true⟩,⟨(.ofNat (nat_lit 1621596709)),(.ofNat (nat_lit 1621628719)),true⟩,⟨(.ofNat (nat_lit 3307738204537)),(.ofNat (nat_lit 3307738236549)),true⟩,⟨(.ofNat (nat_lit 1518865765945)),(.ofNat (nat_lit 1518865797955)),true⟩,⟨(.ofNat (nat_lit 311050308767)),(.ofNat (nat_lit 311050340777)),true⟩,⟨(.ofNat (nat_lit 627776300790)),(.ofNat (nat_lit 627776332800)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 36264100110266)),(.ofNat (nat_lit 36264100170923)),true⟩,⟨(.ofNat (nat_lit 15873272352306)),(.ofNat (nat_lit 15873272396950)),true⟩,⟨(.ofNat (nat_lit 3146054103922)),(.ofNat (nat_lit 3146054138414)),true⟩,⟨(.ofNat (nat_lit 6220226193562)),(.ofNat (nat_lit 6220226230473)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 141482726657476762571)),(.ofNat (nat_lit 141482726657476765292)),true⟩⟩

theorem page384 : Span 3840 3850 list384 total384 :=
  ⟨.link (by decide +kernel) Page384.sums3840 <|
    .link (by decide +kernel) Page384.sums3841 <|
    .link (by decide +kernel) Page384.sums3842 <|
    .link (by decide +kernel) Page384.sums3843 <|
    .link (by decide +kernel) Page384.sums3844 <|
    .link (by decide +kernel) Page384.sums3845 <|
    .link (by decide +kernel) Page384.sums3846 <|
    .link (by decide +kernel) Page384.sums3847 <|
    .link (by decide +kernel) Page384.sums3848 <|
    .link (by decide +kernel) Page384.sums3849 <| .nil 3850,
    by decide +kernel⟩

noncomputable def list388 : List Wide := [Page388.cells3880,Page388.cells3881,Page388.cells3882,Page388.cells3883,Page388.cells3884,Page388.cells3885,Page388.cells3886,Page388.cells3887,Page388.cells3888,Page388.cells3889]

noncomputable def total388 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13887999479)),(.ofNat (nat_lit 13888031491)),true⟩,⟨(.ofNat (nat_lit 37883682446)),(.ofNat (nat_lit 37883714458)),true⟩,⟨(.ofNat (nat_lit 285544504199972)),(.ofNat (nat_lit 285544504231983)),true⟩,⟨(.ofNat (nat_lit 103649372331284)),(.ofNat (nat_lit 103649372363296)),true⟩,⟨(.ofNat (nat_lit 22421887958120)),(.ofNat (nat_lit 22421887990131)),true⟩,⟨(.ofNat (nat_lit 39188038544462)),(.ofNat (nat_lit 39188038576473)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3378453511079085)),(.ofNat (nat_lit 3378453513448091)),true⟩,⟨(.ofNat (nat_lit 1222153444847548)),(.ofNat (nat_lit 1222153445829570)),true⟩,⟨(.ofNat (nat_lit 265553847143972)),(.ofNat (nat_lit 265553847404595)),true⟩,⟨(.ofNat (nat_lit 454345344744107)),(.ofNat (nat_lit 454345345145739)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 946539140)),(.ofNat (nat_lit 946571150)),true⟩,⟨(.ofNat (nat_lit 2298531800)),(.ofNat (nat_lit 2298563811)),true⟩,⟨(.ofNat (nat_lit 4516327060857)),(.ofNat (nat_lit 4516327092867)),true⟩,⟨(.ofNat (nat_lit 2007971062527)),(.ofNat (nat_lit 2007971094538)),true⟩,⟨(.ofNat (nat_lit 417641162674)),(.ofNat (nat_lit 417641194684)),true⟩,⟨(.ofNat (nat_lit 793935034580)),(.ofNat (nat_lit 793935066591)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 47506836273145)),(.ofNat (nat_lit 47506836341750)),true⟩,⟨(.ofNat (nat_lit 20145529310687)),(.ofNat (nat_lit 20145529358302)),true⟩,⟨(.ofNat (nat_lit 4030408419340)),(.ofNat (nat_lit 4030408454428)),true⟩,⟨(.ofNat (nat_lit 7541208142356)),(.ofNat (nat_lit 7541208180128)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 122142405461451171571)),(.ofNat (nat_lit 122142405461451174292)),true⟩⟩

theorem page388 : Span 3880 3890 list388 total388 :=
  ⟨.link (by decide +kernel) Page388.sums3880 <|
    .link (by decide +kernel) Page388.sums3881 <|
    .link (by decide +kernel) Page388.sums3882 <|
    .link (by decide +kernel) Page388.sums3883 <|
    .link (by decide +kernel) Page388.sums3884 <|
    .link (by decide +kernel) Page388.sums3885 <|
    .link (by decide +kernel) Page388.sums3886 <|
    .link (by decide +kernel) Page388.sums3887 <|
    .link (by decide +kernel) Page388.sums3888 <|
    .link (by decide +kernel) Page388.sums3889 <| .nil 3890,
    by decide +kernel⟩

noncomputable def list392 : List Wide := [Page392.cells3920,Page392.cells3921,Page392.cells3922,Page392.cells3923,Page392.cells3924,Page392.cells3925,Page392.cells3926,Page392.cells3927,Page392.cells3928,Page392.cells3929]

noncomputable def total392 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8029073801)),(.ofNat (nat_lit 8029105811)),true⟩,⟨(.ofNat (nat_lit 21789577494)),(.ofNat (nat_lit 21789609505)),true⟩,⟨(.ofNat (nat_lit 141814106278101)),(.ofNat (nat_lit 141814106310111)),true⟩,⟨(.ofNat (nat_lit 51271965657820)),(.ofNat (nat_lit 51271965689830)),true⟩,⟨(.ofNat (nat_lit 11067888213178)),(.ofNat (nat_lit 11067888245188)),true⟩,⟨(.ofNat (nat_lit 19376904186388)),(.ofNat (nat_lit 19376904218398)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1561487988933037)),(.ofNat (nat_lit 1561487989995125)),true⟩,⟨(.ofNat (nat_lit 565952854326977)),(.ofNat (nat_lit 565952854785892)),true⟩,⟨(.ofNat (nat_lit 122997373317042)),(.ofNat (nat_lit 122997373453028)),true⟩,⟨(.ofNat (nat_lit 211203375645829)),(.ofNat (nat_lit 211203375845859)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 402634675)),(.ofNat (nat_lit 402666686)),true⟩,⟨(.ofNat (nat_lit 970015467)),(.ofNat (nat_lit 970047479)),true⟩,⟨(.ofNat (nat_lit 1162839478292)),(.ofNat (nat_lit 1162839510302)),true⟩,⟨(.ofNat (nat_lit 507234807210)),(.ofNat (nat_lit 507234839220)),true⟩,⟨(.ofNat (nat_lit 105637928410)),(.ofNat (nat_lit 105637960420)),true⟩,⟨(.ofNat (nat_lit 210590093659)),(.ofNat (nat_lit 210590125669)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11117674119635)),(.ofNat (nat_lit 11117674161256)),true⟩,⟨(.ofNat (nat_lit 4613402395210)),(.ofNat (nat_lit 4613402431197)),true⟩,⟨(.ofNat (nat_lit 918634167564)),(.ofNat (nat_lit 918634200357)),true⟩,⟨(.ofNat (nat_lit 1806227031169)),(.ofNat (nat_lit 1806227064725)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 89015463864048881573)),(.ofNat (nat_lit 89015463864048884293)),true⟩⟩

theorem page392 : Span 3920 3930 list392 total392 :=
  ⟨.link (by decide +kernel) Page392.sums3920 <|
    .link (by decide +kernel) Page392.sums3921 <|
    .link (by decide +kernel) Page392.sums3922 <|
    .link (by decide +kernel) Page392.sums3923 <|
    .link (by decide +kernel) Page392.sums3924 <|
    .link (by decide +kernel) Page392.sums3925 <|
    .link (by decide +kernel) Page392.sums3926 <|
    .link (by decide +kernel) Page392.sums3927 <|
    .link (by decide +kernel) Page392.sums3928 <|
    .link (by decide +kernel) Page392.sums3929 <| .nil 3930,
    by decide +kernel⟩

noncomputable def list396 : List Wide := [Page396.cells3960,Page396.cells3961,Page396.cells3962,Page396.cells3963,Page396.cells3964,Page396.cells3965,Page396.cells3966,Page396.cells3967,Page396.cells3968,Page396.cells3969]

noncomputable def total396 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12175877757)),(.ofNat (nat_lit 12175909768)),true⟩,⟨(.ofNat (nat_lit 33687941675)),(.ofNat (nat_lit 33687973687)),true⟩,⟨(.ofNat (nat_lit 363047488733668)),(.ofNat (nat_lit 363047488765679)),true⟩,⟨(.ofNat (nat_lit 130640540379560)),(.ofNat (nat_lit 130640540411570)),true⟩,⟨(.ofNat (nat_lit 27966375032183)),(.ofNat (nat_lit 27966375064193)),true⟩,⟨(.ofNat (nat_lit 48979339342692)),(.ofNat (nat_lit 48979339374702)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4805272868764254)),(.ofNat (nat_lit 4805272872381400)),true⟩,⟨(.ofNat (nat_lit 1722465575626945)),(.ofNat (nat_lit 1722465577077884)),true⟩,⟨(.ofNat (nat_lit 370895394741190)),(.ofNat (nat_lit 370895395107431)),true⟩,⟨(.ofNat (nat_lit 635218341376560)),(.ofNat (nat_lit 635218341952823)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1749473978)),(.ofNat (nat_lit 1749505988)),true⟩,⟨(.ofNat (nat_lit 4234290235)),(.ofNat (nat_lit 4234322245)),true⟩,⟨(.ofNat (nat_lit 10135319860093)),(.ofNat (nat_lit 10135319892103)),true⟩,⟨(.ofNat (nat_lit 4280142480691)),(.ofNat (nat_lit 4280142512701)),true⟩,⟨(.ofNat (nat_lit 817140344362)),(.ofNat (nat_lit 817140376376)),true⟩,⟨(.ofNat (nat_lit 1632199812317)),(.ofNat (nat_lit 1632199844327)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 111835650786277)),(.ofNat (nat_lit 111835650936348)),true⟩,⟨(.ofNat (nat_lit 44805378060190)),(.ofNat (nat_lit 44805378138970)),true⟩,⟨(.ofNat (nat_lit 8099647372047)),(.ofNat (nat_lit 8099647412320)),true⟩,⟨(.ofNat (nat_lit 16086281777013)),(.ofNat (nat_lit 16086281825434)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 94737138177046983507)),(.ofNat (nat_lit 94737138177046986227)),true⟩⟩

theorem page396 : Span 3960 3970 list396 total396 :=
  ⟨.link (by decide +kernel) Page396.sums3960 <|
    .link (by decide +kernel) Page396.sums3961 <|
    .link (by decide +kernel) Page396.sums3962 <|
    .link (by decide +kernel) Page396.sums3963 <|
    .link (by decide +kernel) Page396.sums3964 <|
    .link (by decide +kernel) Page396.sums3965 <|
    .link (by decide +kernel) Page396.sums3966 <|
    .link (by decide +kernel) Page396.sums3967 <|
    .link (by decide +kernel) Page396.sums3968 <|
    .link (by decide +kernel) Page396.sums3969 <| .nil 3970,
    by decide +kernel⟩

noncomputable def list400 : List Wide := [Page400.cells4000,Page400.cells4001,Page400.cells4002,Page400.cells4003,Page400.cells4004,Page400.cells4005,Page400.cells4006,Page400.cells4007,Page400.cells4008,Page400.cells4009]

noncomputable def total400 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10137365053)),(.ofNat (nat_lit 10137397063)),true⟩,⟨(.ofNat (nat_lit 27826379507)),(.ofNat (nat_lit 27826411519)),true⟩,⟨(.ofNat (nat_lit 220177253606969)),(.ofNat (nat_lit 220177253638979)),true⟩,⟨(.ofNat (nat_lit 79472841260011)),(.ofNat (nat_lit 79472841292022)),true⟩,⟨(.ofNat (nat_lit 17045584577269)),(.ofNat (nat_lit 17045584609280)),true⟩,⟨(.ofNat (nat_lit 29875211622596)),(.ofNat (nat_lit 29875211654606)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2606336282735547)),(.ofNat (nat_lit 2606336284592676)),true⟩,⟨(.ofNat (nat_lit 939368637258444)),(.ofNat (nat_lit 939368638029330)),true⟩,⟨(.ofNat (nat_lit 202861498262028)),(.ofNat (nat_lit 202861498470924)),true⟩,⟨(.ofNat (nat_lit 347929328308500)),(.ofNat (nat_lit 347929328626901)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 908874266)),(.ofNat (nat_lit 908906276)),true⟩,⟨(.ofNat (nat_lit 2200100687)),(.ofNat (nat_lit 2200132697)),true⟩,⟨(.ofNat (nat_lit 3930202993933)),(.ofNat (nat_lit 3930203025943)),true⟩,⟨(.ofNat (nat_lit 1610424112809)),(.ofNat (nat_lit 1610424144821)),true⟩,⟨(.ofNat (nat_lit 316831394662)),(.ofNat (nat_lit 316831426672)),true⟩,⟨(.ofNat (nat_lit 605365839664)),(.ofNat (nat_lit 605365871675)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 39959332753008)),(.ofNat (nat_lit 39959332823973)),true⟩,⟨(.ofNat (nat_lit 15516179049389)),(.ofNat (nat_lit 15516179096286)),true⟩,⟨(.ofNat (nat_lit 2876671964520)),(.ofNat (nat_lit 2876671999206)),true⟩,⟨(.ofNat (nat_lit 5457357818602)),(.ofNat (nat_lit 5457357855689)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 96520442270292726818)),(.ofNat (nat_lit 96520442270292729539)),true⟩⟩

theorem page400 : Span 4000 4010 list400 total400 :=
  ⟨.link (by decide +kernel) Page400.sums4000 <|
    .link (by decide +kernel) Page400.sums4001 <|
    .link (by decide +kernel) Page400.sums4002 <|
    .link (by decide +kernel) Page400.sums4003 <|
    .link (by decide +kernel) Page400.sums4004 <|
    .link (by decide +kernel) Page400.sums4005 <|
    .link (by decide +kernel) Page400.sums4006 <|
    .link (by decide +kernel) Page400.sums4007 <|
    .link (by decide +kernel) Page400.sums4008 <|
    .link (by decide +kernel) Page400.sums4009 <| .nil 4010,
    by decide +kernel⟩

noncomputable def list404 : List Wide := [Page404.cells4040,Page404.cells4041,Page404.cells4042,Page404.cells4043,Page404.cells4044,Page404.cells4045,Page404.cells4046,Page404.cells4047,Page404.cells4048,Page404.cells4049]

noncomputable def total404 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11136330924)),(.ofNat (nat_lit 11136362937)),true⟩,⟨(.ofNat (nat_lit 30888436645)),(.ofNat (nat_lit 30888468655)),true⟩,⟨(.ofNat (nat_lit 354582851934318)),(.ofNat (nat_lit 354582851966328)),true⟩,⟨(.ofNat (nat_lit 127186152003700)),(.ofNat (nat_lit 127186152035711)),true⟩,⟨(.ofNat (nat_lit 27257226180048)),(.ofNat (nat_lit 27257226212058)),true⟩,⟨(.ofNat (nat_lit 47375261251597)),(.ofNat (nat_lit 47375261283609)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4679467585233675)),(.ofNat (nat_lit 4679467588762260)),true⟩,⟨(.ofNat (nat_lit 1673918342039321)),(.ofNat (nat_lit 1673918343452272)),true⟩,⟨(.ofNat (nat_lit 360600913804630)),(.ofNat (nat_lit 360600914161973)),true⟩,⟨(.ofNat (nat_lit 614919982728654)),(.ofNat (nat_lit 614919983288649)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1838424467)),(.ofNat (nat_lit 1838456480)),true⟩,⟨(.ofNat (nat_lit 4444278991)),(.ofNat (nat_lit 4444311001)),true⟩,⟨(.ofNat (nat_lit 10923440533170)),(.ofNat (nat_lit 10923440565180)),true⟩,⟨(.ofNat (nat_lit 4373354928469)),(.ofNat (nat_lit 4373354960479)),true⟩,⟨(.ofNat (nat_lit 851501583183)),(.ofNat (nat_lit 851501615195)),true⟩,⟨(.ofNat (nat_lit 1570519369941)),(.ofNat (nat_lit 1570519401951)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 118572972038961)),(.ofNat (nat_lit 118572972195885)),true⟩,⟨(.ofNat (nat_lit 45056895559265)),(.ofNat (nat_lit 45056895638043)),true⟩,⟨(.ofNat (nat_lit 8222125819403)),(.ofNat (nat_lit 8222125859665)),true⟩,⟨(.ofNat (nat_lit 15170152261309)),(.ofNat (nat_lit 15170152308602)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 84811436017219088071)),(.ofNat (nat_lit 84811436017219090791)),true⟩⟩

theorem page404 : Span 4040 4050 list404 total404 :=
  ⟨.link (by decide +kernel) Page404.sums4040 <|
    .link (by decide +kernel) Page404.sums4041 <|
    .link (by decide +kernel) Page404.sums4042 <|
    .link (by decide +kernel) Page404.sums4043 <|
    .link (by decide +kernel) Page404.sums4044 <|
    .link (by decide +kernel) Page404.sums4045 <|
    .link (by decide +kernel) Page404.sums4046 <|
    .link (by decide +kernel) Page404.sums4047 <|
    .link (by decide +kernel) Page404.sums4048 <|
    .link (by decide +kernel) Page404.sums4049 <| .nil 4050,
    by decide +kernel⟩

noncomputable def list408 : List Wide := [Page408.cells4080,Page408.cells4081,Page408.cells4082,Page408.cells4083,Page408.cells4084,Page408.cells4085,Page408.cells4086,Page408.cells4087,Page408.cells4088,Page408.cells4089]

noncomputable def total408 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10195739442)),(.ofNat (nat_lit 10195771452)),true⟩,⟨(.ofNat (nat_lit 28289092460)),(.ofNat (nat_lit 28289124470)),true⟩,⟨(.ofNat (nat_lit 300915428752713)),(.ofNat (nat_lit 300915428784724)),true⟩,⟨(.ofNat (nat_lit 107034675551334)),(.ofNat (nat_lit 107034675583345)),true⟩,⟨(.ofNat (nat_lit 23295177362296)),(.ofNat (nat_lit 23295177394308)),true⟩,⟨(.ofNat (nat_lit 40047086762401)),(.ofNat (nat_lit 40047086794412)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3816508660881948)),(.ofNat (nat_lit 3816508663665042)),true⟩,⟨(.ofNat (nat_lit 1361016218671963)),(.ofNat (nat_lit 1361016219798802)),true⟩,⟨(.ofNat (nat_lit 296688961230142)),(.ofNat (nat_lit 296688961524359)),true⟩,⟨(.ofNat (nat_lit 502584149032379)),(.ofNat (nat_lit 502584149487459)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3295747120)),(.ofNat (nat_lit 3295779130)),true⟩,⟨(.ofNat (nat_lit 7936794613)),(.ofNat (nat_lit 7936826625)),true⟩,⟨(.ofNat (nat_lit 11570513455452)),(.ofNat (nat_lit 11570513487463)),true⟩,⟨(.ofNat (nat_lit 4371068231361)),(.ofNat (nat_lit 4371068263372)),true⟩,⟨(.ofNat (nat_lit 1022587084448)),(.ofNat (nat_lit 1022587116459)),true⟩,⟨(.ofNat (nat_lit 1795748901489)),(.ofNat (nat_lit 1795748933501)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 114813332044299)),(.ofNat (nat_lit 114813332202793)),true⟩,⟨(.ofNat (nat_lit 40627080652113)),(.ofNat (nat_lit 40627080727407)),true⟩,⟨(.ofNat (nat_lit 9113909121118)),(.ofNat (nat_lit 9113909162688)),true⟩,⟨(.ofNat (nat_lit 15611963797991)),(.ofNat (nat_lit 15611963846329)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 78941696838079773118)),(.ofNat (nat_lit 78941696838079775838)),true⟩⟩

theorem page408 : Span 4080 4090 list408 total408 :=
  ⟨.link (by decide +kernel) Page408.sums4080 <|
    .link (by decide +kernel) Page408.sums4081 <|
    .link (by decide +kernel) Page408.sums4082 <|
    .link (by decide +kernel) Page408.sums4083 <|
    .link (by decide +kernel) Page408.sums4084 <|
    .link (by decide +kernel) Page408.sums4085 <|
    .link (by decide +kernel) Page408.sums4086 <|
    .link (by decide +kernel) Page408.sums4087 <|
    .link (by decide +kernel) Page408.sums4088 <|
    .link (by decide +kernel) Page408.sums4089 <| .nil 4090,
    by decide +kernel⟩

noncomputable def list412 : List Wide := [Page412.cells4120,Page412.cells4121,Page412.cells4122,Page412.cells4123,Page412.cells4124,Page412.cells4125,Page412.cells4126,Page412.cells4127,Page412.cells4128,Page412.cells4129]

noncomputable def total412 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11919274344)),(.ofNat (nat_lit 11919306354)),true⟩,⟨(.ofNat (nat_lit 33220391117)),(.ofNat (nat_lit 33220423128)),true⟩,⟨(.ofNat (nat_lit 432871809052654)),(.ofNat (nat_lit 432871809084664)),true⟩,⟨(.ofNat (nat_lit 153456625211506)),(.ofNat (nat_lit 153456625243516)),true⟩,⟨(.ofNat (nat_lit 33420132028565)),(.ofNat (nat_lit 33420132060576)),true⟩,⟨(.ofNat (nat_lit 56981179043921)),(.ofNat (nat_lit 56981179075932)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5791221277287673)),(.ofNat (nat_lit 5791221281650041)),true⟩,⟨(.ofNat (nat_lit 2056623515136465)),(.ofNat (nat_lit 2056623516868004)),true⟩,⟨(.ofNat (nat_lit 447778730889484)),(.ofNat (nat_lit 447778731325134)),true⟩,⟨(.ofNat (nat_lit 754515580120802)),(.ofNat (nat_lit 754515580803027)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3572285177)),(.ofNat (nat_lit 3572317189)),true⟩,⟨(.ofNat (nat_lit 8607982671)),(.ofNat (nat_lit 8608014682)),true⟩,⟨(.ofNat (nat_lit 17493707636876)),(.ofNat (nat_lit 17493707668887)),true⟩,⟨(.ofNat (nat_lit 6286216124306)),(.ofNat (nat_lit 6286216156317)),true⟩,⟨(.ofNat (nat_lit 1505042165198)),(.ofNat (nat_lit 1505042197208)),true⟩,⟨(.ofNat (nat_lit 2396887973748)),(.ofNat (nat_lit 2396888005760)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 184341314512938)),(.ofNat (nat_lit 184341314764136)),true⟩,⟨(.ofNat (nat_lit 61963242868570)),(.ofNat (nat_lit 61963242971661)),true⟩,⟨(.ofNat (nat_lit 14142442847947)),(.ofNat (nat_lit 14142442895837)),true⟩,⟨(.ofNat (nat_lit 22035639510546)),(.ofNat (nat_lit 22035639567134)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 80301488726346413670)),(.ofNat (nat_lit 80301488726346416390)),true⟩⟩

theorem page412 : Span 4120 4130 list412 total412 :=
  ⟨.link (by decide +kernel) Page412.sums4120 <|
    .link (by decide +kernel) Page412.sums4121 <|
    .link (by decide +kernel) Page412.sums4122 <|
    .link (by decide +kernel) Page412.sums4123 <|
    .link (by decide +kernel) Page412.sums4124 <|
    .link (by decide +kernel) Page412.sums4125 <|
    .link (by decide +kernel) Page412.sums4126 <|
    .link (by decide +kernel) Page412.sums4127 <|
    .link (by decide +kernel) Page412.sums4128 <|
    .link (by decide +kernel) Page412.sums4129 <| .nil 4130,
    by decide +kernel⟩

noncomputable def list416 : List Wide := [Page416.cells4160,Page416.cells4161,Page416.cells4162,Page416.cells4163,Page416.cells4164,Page416.cells4165,Page416.cells4166,Page416.cells4167,Page416.cells4168,Page416.cells4169]

noncomputable def total416 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12059173498)),(.ofNat (nat_lit 12059205509)),true⟩,⟨(.ofNat (nat_lit 33756693377)),(.ofNat (nat_lit 33756725388)),true⟩,⟨(.ofNat (nat_lit 498732705901673)),(.ofNat (nat_lit 498732705933684)),true⟩,⟨(.ofNat (nat_lit 176785443673384)),(.ofNat (nat_lit 176785443705394)),true⟩,⟨(.ofNat (nat_lit 38361545751102)),(.ofNat (nat_lit 38361545783112)),true⟩,⟨(.ofNat (nat_lit 65398559993714)),(.ofNat (nat_lit 65398560025724)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6764678973704932)),(.ofNat (nat_lit 6764678978889104)),true⟩,⟨(.ofNat (nat_lit 2399327699098465)),(.ofNat (nat_lit 2399327701140852)),true⟩,⟨(.ofNat (nat_lit 520697670487882)),(.ofNat (nat_lit 520697670994658)),true⟩,⟨(.ofNat (nat_lit 877358353396658)),(.ofNat (nat_lit 877358354193670)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3765174924)),(.ofNat (nat_lit 3765206935)),true⟩,⟨(.ofNat (nat_lit 9092200503)),(.ofNat (nat_lit 9092232516)),true⟩,⟨(.ofNat (nat_lit 23970444216975)),(.ofNat (nat_lit 23970444248985)),true⟩,⟨(.ofNat (nat_lit 8227254360870)),(.ofNat (nat_lit 8227254392881)),true⟩,⟨(.ofNat (nat_lit 1897116298496)),(.ofNat (nat_lit 1897116330507)),true⟩,⟨(.ofNat (nat_lit 2893250771829)),(.ofNat (nat_lit 2893250803839)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 253213187592540)),(.ofNat (nat_lit 253213187933705)),true⟩,⟨(.ofNat (nat_lit 81096969109559)),(.ofNat (nat_lit 81096969236571)),true⟩,⟨(.ofNat (nat_lit 17611619222759)),(.ofNat (nat_lit 17611619274732)),true⟩,⟨(.ofNat (nat_lit 26539715045788)),(.ofNat (nat_lit 26539715107722)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 70484165738074948595)),(.ofNat (nat_lit 70484165738074951316)),true⟩⟩

theorem page416 : Span 4160 4170 list416 total416 :=
  ⟨.link (by decide +kernel) Page416.sums4160 <|
    .link (by decide +kernel) Page416.sums4161 <|
    .link (by decide +kernel) Page416.sums4162 <|
    .link (by decide +kernel) Page416.sums4163 <|
    .link (by decide +kernel) Page416.sums4164 <|
    .link (by decide +kernel) Page416.sums4165 <|
    .link (by decide +kernel) Page416.sums4166 <|
    .link (by decide +kernel) Page416.sums4167 <|
    .link (by decide +kernel) Page416.sums4168 <|
    .link (by decide +kernel) Page416.sums4169 <| .nil 4170,
    by decide +kernel⟩

noncomputable def list420 : List Wide := [Page420.cells4200,Page420.cells4201,Page420.cells4202,Page420.cells4203,Page420.cells4204,Page420.cells4205,Page420.cells4206,Page420.cells4207,Page420.cells4208,Page420.cells4209]

noncomputable def total420 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 7809115073)),(.ofNat (nat_lit 7809147083)),true⟩,⟨(.ofNat (nat_lit 21585198100)),(.ofNat (nat_lit 21585230110)),true⟩,⟨(.ofNat (nat_lit 261964876382428)),(.ofNat (nat_lit 261964876414438)),true⟩,⟨(.ofNat (nat_lit 92357947533187)),(.ofNat (nat_lit 92357947565197)),true⟩,⟨(.ofNat (nat_lit 20185196678634)),(.ofNat (nat_lit 20185196710644)),true⟩,⟨(.ofNat (nat_lit 34011422644164)),(.ofNat (nat_lit 34011422676175)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3192065347895713)),(.ofNat (nat_lit 3192065350186831)),true⟩,⟨(.ofNat (nat_lit 1133436257084830)),(.ofNat (nat_lit 1133436258017328)),true⟩,⟨(.ofNat (nat_lit 247812968901984)),(.ofNat (nat_lit 247812969151073)),true⟩,⟨(.ofNat (nat_lit 415089509722411)),(.ofNat (nat_lit 415089510101071)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1893789720)),(.ofNat (nat_lit 1893821730)),true⟩,⟨(.ofNat (nat_lit 4559581891)),(.ofNat (nat_lit 4559613902)),true⟩,⟨(.ofNat (nat_lit 8566130971637)),(.ofNat (nat_lit 8566131003647)),true⟩,⟨(.ofNat (nat_lit 2800926568634)),(.ofNat (nat_lit 2800926600644)),true⟩,⟨(.ofNat (nat_lit 708773739387)),(.ofNat (nat_lit 708773771398)),true⟩,⟨(.ofNat (nat_lit 1009327247646)),(.ofNat (nat_lit 1009327279656)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 84085351009769)),(.ofNat (nat_lit 84085351134631)),true⟩,⟨(.ofNat (nat_lit 25802955107831)),(.ofNat (nat_lit 25802955167006)),true⟩,⟨(.ofNat (nat_lit 6167544192553)),(.ofNat (nat_lit 6167544230831)),true⟩,⟨(.ofNat (nat_lit 8626531797027)),(.ofNat (nat_lit 8626531837777)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 55480201490846357160)),(.ofNat (nat_lit 55480201490846359880)),true⟩⟩

theorem page420 : Span 4200 4210 list420 total420 :=
  ⟨.link (by decide +kernel) Page420.sums4200 <|
    .link (by decide +kernel) Page420.sums4201 <|
    .link (by decide +kernel) Page420.sums4202 <|
    .link (by decide +kernel) Page420.sums4203 <|
    .link (by decide +kernel) Page420.sums4204 <|
    .link (by decide +kernel) Page420.sums4205 <|
    .link (by decide +kernel) Page420.sums4206 <|
    .link (by decide +kernel) Page420.sums4207 <|
    .link (by decide +kernel) Page420.sums4208 <|
    .link (by decide +kernel) Page420.sums4209 <| .nil 4210,
    by decide +kernel⟩

noncomputable def list424 : List Wide := [Page424.cells4240,Page424.cells4241,Page424.cells4242,Page424.cells4243,Page424.cells4244,Page424.cells4245,Page424.cells4246,Page424.cells4247,Page424.cells4248,Page424.cells4249]

noncomputable def total424 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 14122756585)),(.ofNat (nat_lit 14122788595)),true⟩,⟨(.ofNat (nat_lit 39823543934)),(.ofNat (nat_lit 39823575946)),true⟩,⟨(.ofNat (nat_lit 774135145974668)),(.ofNat (nat_lit 774135146006679)),true⟩,⟨(.ofNat (nat_lit 272564762072275)),(.ofNat (nat_lit 272564762104285)),true⟩,⟨(.ofNat (nat_lit 59133527164310)),(.ofNat (nat_lit 59133527196320)),true⟩,⟨(.ofNat (nat_lit 100055235648983)),(.ofNat (nat_lit 100055235680993)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11476582582864122)),(.ofNat (nat_lit 11476582592076015)),true⟩,⟨(.ofNat (nat_lit 4046062849350479)),(.ofNat (nat_lit 4046062852901315)),true⟩,⟨(.ofNat (nat_lit 876505231608870)),(.ofNat (nat_lit 876505232462786)),true⟩,⟨(.ofNat (nat_lit 1470662310857936)),(.ofNat (nat_lit 1470662312215803)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4024638744)),(.ofNat (nat_lit 4024670755)),true⟩,⟨(.ofNat (nat_lit 9706068849)),(.ofNat (nat_lit 9706100860)),true⟩,⟨(.ofNat (nat_lit 32122379526498)),(.ofNat (nat_lit 32122379558509)),true⟩,⟨(.ofNat (nat_lit 10279053775993)),(.ofNat (nat_lit 10279053808004)),true⟩,⟨(.ofNat (nat_lit 2460027690465)),(.ofNat (nat_lit 2460027722475)),true⟩,⟨(.ofNat (nat_lit 3450199803405)),(.ofNat (nat_lit 3450199835415)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 365435965033581)),(.ofNat (nat_lit 365435965544085)),true⟩,⟨(.ofNat (nat_lit 108743947917199)),(.ofNat (nat_lit 108743948085334)),true⟩,⟨(.ofNat (nat_lit 24316514525973)),(.ofNat (nat_lit 24316514587245)),true⟩,⟨(.ofNat (nat_lit 33692194979476)),(.ofNat (nat_lit 33692195051799)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74843106109594167442)),(.ofNat (nat_lit 74843106109594170163)),true⟩⟩

theorem page424 : Span 4240 4250 list424 total424 :=
  ⟨.link (by decide +kernel) Page424.sums4240 <|
    .link (by decide +kernel) Page424.sums4241 <|
    .link (by decide +kernel) Page424.sums4242 <|
    .link (by decide +kernel) Page424.sums4243 <|
    .link (by decide +kernel) Page424.sums4244 <|
    .link (by decide +kernel) Page424.sums4245 <|
    .link (by decide +kernel) Page424.sums4246 <|
    .link (by decide +kernel) Page424.sums4247 <|
    .link (by decide +kernel) Page424.sums4248 <|
    .link (by decide +kernel) Page424.sums4249 <| .nil 4250,
    by decide +kernel⟩

noncomputable def list428 : List Wide := [Page428.cells4280,Page428.cells4281,Page428.cells4282,Page428.cells4283,Page428.cells4284,Page428.cells4285,Page428.cells4286,Page428.cells4287,Page428.cells4288,Page428.cells4289]

noncomputable def total428 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11427815569)),(.ofNat (nat_lit 11427847580)),true⟩,⟨(.ofNat (nat_lit 31901420306)),(.ofNat (nat_lit 31901452317)),true⟩,⟨(.ofNat (nat_lit 426399633934599)),(.ofNat (nat_lit 426399633966609)),true⟩,⟨(.ofNat (nat_lit 150551598783136)),(.ofNat (nat_lit 150551598815146)),true⟩,⟨(.ofNat (nat_lit 32751289771680)),(.ofNat (nat_lit 32751289803691)),true⟩,⟨(.ofNat (nat_lit 55441681479988)),(.ofNat (nat_lit 55441681511998)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5568762051265121)),(.ofNat (nat_lit 5568762055463141)),true⟩,⟨(.ofNat (nat_lit 1972535123531142)),(.ofNat (nat_lit 1972535125194746)),true⟩,⟨(.ofNat (nat_lit 428925968375193)),(.ofNat (nat_lit 428925968794632)),true⟩,⟨(.ofNat (nat_lit 720014428313695)),(.ofNat (nat_lit 720014428967110)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2581593249)),(.ofNat (nat_lit 2581625260)),true⟩,⟨(.ofNat (nat_lit 6232385762)),(.ofNat (nat_lit 6232417775)),true⟩,⟨(.ofNat (nat_lit 15189359103373)),(.ofNat (nat_lit 15189359135384)),true⟩,⟨(.ofNat (nat_lit 4767966647380)),(.ofNat (nat_lit 4767966679390)),true⟩,⟨(.ofNat (nat_lit 1154452467186)),(.ofNat (nat_lit 1154452499196)),true⟩,⟨(.ofNat (nat_lit 1578745868171)),(.ofNat (nat_lit 1578745900183)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 155585571294910)),(.ofNat (nat_lit 155585571513158)),true⟩,⟨(.ofNat (nat_lit 45499095780677)),(.ofNat (nat_lit 45499095864456)),true⟩,⟨(.ofNat (nat_lit 10258800767240)),(.ofNat (nat_lit 10258800810372)),true⟩,⟨(.ofNat (nat_lit 13855175852846)),(.ofNat (nat_lit 13855175899790)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 72751636370332705427)),(.ofNat (nat_lit 72751636370332708148)),true⟩⟩

theorem page428 : Span 4280 4290 list428 total428 :=
  ⟨.link (by decide +kernel) Page428.sums4280 <|
    .link (by decide +kernel) Page428.sums4281 <|
    .link (by decide +kernel) Page428.sums4282 <|
    .link (by decide +kernel) Page428.sums4283 <|
    .link (by decide +kernel) Page428.sums4284 <|
    .link (by decide +kernel) Page428.sums4285 <|
    .link (by decide +kernel) Page428.sums4286 <|
    .link (by decide +kernel) Page428.sums4287 <|
    .link (by decide +kernel) Page428.sums4288 <|
    .link (by decide +kernel) Page428.sums4289 <| .nil 4290,
    by decide +kernel⟩

noncomputable def list432 : List Wide := [Page432.cells4320,Page432.cells4321,Page432.cells4322,Page432.cells4323,Page432.cells4324,Page432.cells4325,Page432.cells4326,Page432.cells4327,Page432.cells4328,Page432.cells4329]

noncomputable def total432 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13819004298)),(.ofNat (nat_lit 13819036308)),true⟩,⟨(.ofNat (nat_lit 38983308416)),(.ofNat (nat_lit 38983340427)),true⟩,⟨(.ofNat (nat_lit 761726263973824)),(.ofNat (nat_lit 761726264005836)),true⟩,⟨(.ofNat (nat_lit 268034150958732)),(.ofNat (nat_lit 268034150990742)),true⟩,⟨(.ofNat (nat_lit 58139556651565)),(.ofNat (nat_lit 58139556683575)),true⟩,⟨(.ofNat (nat_lit 98139832298210)),(.ofNat (nat_lit 98139832330220)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11148191924039669)),(.ofNat (nat_lit 11148191932969459)),true⟩,⟨(.ofNat (nat_lit 3929052013817093)),(.ofNat (nat_lit 3929052017261102)),true⟩,⟨(.ofNat (nat_lit 850966926135117)),(.ofNat (nat_lit 850966926964424)),true⟩,⟨(.ofNat (nat_lit 1426126133735776)),(.ofNat (nat_lit 1426126135052114)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3629862326)),(.ofNat (nat_lit 3629894336)),true⟩,⟨(.ofNat (nat_lit 8765942921)),(.ofNat (nat_lit 8765974931)),true⟩,⟨(.ofNat (nat_lit 31048542992567)),(.ofNat (nat_lit 31048543024579)),true⟩,⟨(.ofNat (nat_lit 9575844195742)),(.ofNat (nat_lit 9575844227754)),true⟩,⟨(.ofNat (nat_lit 2287209365914)),(.ofNat (nat_lit 2287209397924)),true⟩,⟨(.ofNat (nat_lit 3039334867755)),(.ofNat (nat_lit 3039334899767)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 348460532297945)),(.ofNat (nat_lit 348460532784828)),true⟩,⟨(.ofNat (nat_lit 100069861515155)),(.ofNat (nat_lit 100069861671953)),true⟩,⟨(.ofNat (nat_lit 22163237130187)),(.ofNat (nat_lit 22163237188560)),true⟩,⟨(.ofNat (nat_lit 29269509148500)),(.ofNat (nat_lit 29269509215238)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 70782301523452931226)),(.ofNat (nat_lit 70782301523452933946)),true⟩⟩

theorem page432 : Span 4320 4330 list432 total432 :=
  ⟨.link (by decide +kernel) Page432.sums4320 <|
    .link (by decide +kernel) Page432.sums4321 <|
    .link (by decide +kernel) Page432.sums4322 <|
    .link (by decide +kernel) Page432.sums4323 <|
    .link (by decide +kernel) Page432.sums4324 <|
    .link (by decide +kernel) Page432.sums4325 <|
    .link (by decide +kernel) Page432.sums4326 <|
    .link (by decide +kernel) Page432.sums4327 <|
    .link (by decide +kernel) Page432.sums4328 <|
    .link (by decide +kernel) Page432.sums4329 <| .nil 4330,
    by decide +kernel⟩

noncomputable def list436 : List Wide := [Page436.cells4360,Page436.cells4361,Page436.cells4362,Page436.cells4363,Page436.cells4364,Page436.cells4365,Page436.cells4366,Page436.cells4367,Page436.cells4368,Page436.cells4369]

noncomputable def total436 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3052624658)),(.ofNat (nat_lit 3052656668)),true⟩,⟨(.ofNat (nat_lit 8863848400)),(.ofNat (nat_lit 8863880410)),true⟩,⟨(.ofNat (nat_lit 91238011796103)),(.ofNat (nat_lit 91238011828119)),true⟩,⟨(.ofNat (nat_lit 33316639109036)),(.ofNat (nat_lit 33316639141047)),true⟩,⟨(.ofNat (nat_lit 7138743374516)),(.ofNat (nat_lit 7138743406527)),true⟩,⟨(.ofNat (nat_lit 12854699384080)),(.ofNat (nat_lit 12854699416092)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1147496509348199)),(.ofNat (nat_lit 1147496510164003)),true⟩,⟨(.ofNat (nat_lit 417354101394836)),(.ofNat (nat_lit 417354101745582)),true⟩,⟨(.ofNat (nat_lit 90141524184426)),(.ofNat (nat_lit 90141524292683)),true⟩,⟨(.ofNat (nat_lit 157560783626626)),(.ofNat (nat_lit 157560783784000)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21407945)),(.ofNat (nat_lit 21439955)),true⟩,⟨(.ofNat (nat_lit 55776474)),(.ofNat (nat_lit 55808484)),true⟩,⟨(.ofNat (nat_lit 168597306498)),(.ofNat (nat_lit 168597338509)),true⟩,⟨(.ofNat (nat_lit 88532860762)),(.ofNat (nat_lit 88532892773)),true⟩,⟨(.ofNat (nat_lit 15158204830)),(.ofNat (nat_lit 15158236840)),true⟩,⟨(.ofNat (nat_lit 41411519004)),(.ofNat (nat_lit 41411551014)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1993226551049)),(.ofNat (nat_lit 1993226584382)),true⟩,⟨(.ofNat (nat_lit 1003969798399)),(.ofNat (nat_lit 1003969831089)),true⟩,⟨(.ofNat (nat_lit 168484271703)),(.ofNat (nat_lit 168484303826)),true⟩,⟨(.ofNat (nat_lit 451064435604)),(.ofNat (nat_lit 451064467924)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 142150289934498125921)),(.ofNat (nat_lit 142150289934498128641)),true⟩⟩

theorem page436 : Span 4360 4370 list436 total436 :=
  ⟨.link (by decide +kernel) Page436.sums4360 <|
    .link (by decide +kernel) Page436.sums4361 <|
    .link (by decide +kernel) Page436.sums4362 <|
    .link (by decide +kernel) Page436.sums4363 <|
    .link (by decide +kernel) Page436.sums4364 <|
    .link (by decide +kernel) Page436.sums4365 <|
    .link (by decide +kernel) Page436.sums4366 <|
    .link (by decide +kernel) Page436.sums4367 <|
    .link (by decide +kernel) Page436.sums4368 <|
    .link (by decide +kernel) Page436.sums4369 <| .nil 4370,
    by decide +kernel⟩

noncomputable def list440 : List Wide := [Page440.cells4400,Page440.cells4401,Page440.cells4402,Page440.cells4403,Page440.cells4404,Page440.cells4405,Page440.cells4406,Page440.cells4407,Page440.cells4408,Page440.cells4409]

noncomputable def total440 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2876517581)),(.ofNat (nat_lit 2876549592)),true⟩,⟨(.ofNat (nat_lit 8273033283)),(.ofNat (nat_lit 8273065295)),true⟩,⟨(.ofNat (nat_lit 75791291514615)),(.ofNat (nat_lit 75791291546625)),true⟩,⟨(.ofNat (nat_lit 27370833482329)),(.ofNat (nat_lit 27370833514341)),true⟩,⟨(.ofNat (nat_lit 6050655408247)),(.ofNat (nat_lit 6050655440258)),true⟩,⟨(.ofNat (nat_lit 10442511081444)),(.ofNat (nat_lit 10442511113455)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 877432204026187)),(.ofNat (nat_lit 877432204622205)),true⟩,⟨(.ofNat (nat_lit 317533548103253)),(.ofNat (nat_lit 317533548368095)),true⟩,⟨(.ofNat (nat_lit 70261597716655)),(.ofNat (nat_lit 70261597805885)),true⟩,⟨(.ofNat (nat_lit 119267024670477)),(.ofNat (nat_lit 119267024794531)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2435936)),(.ofNat (nat_lit 2467946)),true⟩,⟨(.ofNat (nat_lit 6468781)),(.ofNat (nat_lit 6500791)),true⟩,⟨(.ofNat (nat_lit 24024924815)),(.ofNat (nat_lit 24024956825)),true⟩,⟨(.ofNat (nat_lit 11053615083)),(.ofNat (nat_lit 11053647093)),true⟩,⟨(.ofNat (nat_lit 2731825068)),(.ofNat (nat_lit 2731857078)),true⟩,⟨(.ofNat (nat_lit 5027230705)),(.ofNat (nat_lit 5027262716)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 277005503252)),(.ofNat (nat_lit 277005535427)),true⟩,⟨(.ofNat (nat_lit 122339019697)),(.ofNat (nat_lit 122339051783)),true⟩,⟨(.ofNat (nat_lit 29781333760)),(.ofNat (nat_lit 29781365788)),true⟩,⟨(.ofNat (nat_lit 53390839022)),(.ofNat (nat_lit 53390871067)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 129029311726952165886)),(.ofNat (nat_lit 129029311726952168606)),true⟩⟩

theorem page440 : Span 4400 4410 list440 total440 :=
  ⟨.link (by decide +kernel) Page440.sums4400 <|
    .link (by decide +kernel) Page440.sums4401 <|
    .link (by decide +kernel) Page440.sums4402 <|
    .link (by decide +kernel) Page440.sums4403 <|
    .link (by decide +kernel) Page440.sums4404 <|
    .link (by decide +kernel) Page440.sums4405 <|
    .link (by decide +kernel) Page440.sums4406 <|
    .link (by decide +kernel) Page440.sums4407 <|
    .link (by decide +kernel) Page440.sums4408 <|
    .link (by decide +kernel) Page440.sums4409 <| .nil 4410,
    by decide +kernel⟩

noncomputable def list444 : List Wide := [Page444.cells4440,Page444.cells4441,Page444.cells4442,Page444.cells4443,Page444.cells4444,Page444.cells4445,Page444.cells4446,Page444.cells4447,Page444.cells4448,Page444.cells4449]

noncomputable def total444 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3433422176)),(.ofNat (nat_lit 3433454189)),true⟩,⟨(.ofNat (nat_lit 9908220036)),(.ofNat (nat_lit 9908252047)),true⟩,⟨(.ofNat (nat_lit 94999921458759)),(.ofNat (nat_lit 94999921490770)),true⟩,⟨(.ofNat (nat_lit 34666368458362)),(.ofNat (nat_lit 34666368490374)),true⟩,⟨(.ofNat (nat_lit 7450814722961)),(.ofNat (nat_lit 7450814754971)),true⟩,⟨(.ofNat (nat_lit 13294156726628)),(.ofNat (nat_lit 13294156758638)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1127765175505162)),(.ofNat (nat_lit 1127765176281272)),true⟩,⟨(.ofNat (nat_lit 410826441753508)),(.ofNat (nat_lit 410826442091647)),true⟩,⟨(.ofNat (nat_lit 88963764443362)),(.ofNat (nat_lit 88963764549338)),true⟩,⟨(.ofNat (nat_lit 154736694204419)),(.ofNat (nat_lit 154736694357178)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7392826)),(.ofNat (nat_lit 7424836)),true⟩,⟨(.ofNat (nat_lit 19247944)),(.ofNat (nat_lit 19279954)),true⟩,⟨(.ofNat (nat_lit 40613367108)),(.ofNat (nat_lit 40613399118)),true⟩,⟨(.ofNat (nat_lit 20757005336)),(.ofNat (nat_lit 20757037346)),true⟩,⟨(.ofNat (nat_lit 4086316955)),(.ofNat (nat_lit 4086348965)),true⟩,⟨(.ofNat (nat_lit 9698878623)),(.ofNat (nat_lit 9698910633)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 434023025522)),(.ofNat (nat_lit 434023057782)),true⟩,⟨(.ofNat (nat_lit 212532248880)),(.ofNat (nat_lit 212532281016)),true⟩,⟨(.ofNat (nat_lit 40820959483)),(.ofNat (nat_lit 40820991518)),true⟩,⟨(.ofNat (nat_lit 95053602882)),(.ofNat (nat_lit 95053634949)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 187503484355961617438)),(.ofNat (nat_lit 187503484355961620158)),true⟩⟩

theorem page444 : Span 4440 4450 list444 total444 :=
  ⟨.link (by decide +kernel) Page444.sums4440 <|
    .link (by decide +kernel) Page444.sums4441 <|
    .link (by decide +kernel) Page444.sums4442 <|
    .link (by decide +kernel) Page444.sums4443 <|
    .link (by decide +kernel) Page444.sums4444 <|
    .link (by decide +kernel) Page444.sums4445 <|
    .link (by decide +kernel) Page444.sums4446 <|
    .link (by decide +kernel) Page444.sums4447 <|
    .link (by decide +kernel) Page444.sums4448 <|
    .link (by decide +kernel) Page444.sums4449 <| .nil 4450,
    by decide +kernel⟩

noncomputable def list448 : List Wide := [Page448.cells4480,Page448.cells4481,Page448.cells4482,Page448.cells4483,Page448.cells4484,Page448.cells4485,Page448.cells4486,Page448.cells4487,Page448.cells4488,Page448.cells4489]

noncomputable def total448 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3094996446)),(.ofNat (nat_lit 3095028457)),true⟩,⟨(.ofNat (nat_lit 9037823412)),(.ofNat (nat_lit 9037855424)),true⟩,⟨(.ofNat (nat_lit 111534263709617)),(.ofNat (nat_lit 111534263741629)),true⟩,⟨(.ofNat (nat_lit 40617141027099)),(.ofNat (nat_lit 40617141059112)),true⟩,⟨(.ofNat (nat_lit 8700480095475)),(.ofNat (nat_lit 8700480127489)),true⟩,⟨(.ofNat (nat_lit 15501681509001)),(.ofNat (nat_lit 15501681541012)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1418169275520744)),(.ofNat (nat_lit 1418169276530069)),true⟩,⟨(.ofNat (nat_lit 514224887246064)),(.ofNat (nat_lit 514224887673488)),true⟩,⟨(.ofNat (nat_lit 110978692086412)),(.ofNat (nat_lit 110978692212854)),true⟩,⟨(.ofNat (nat_lit 192490755052305)),(.ofNat (nat_lit 192490755238687)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12556414)),(.ofNat (nat_lit 12588424)),true⟩,⟨(.ofNat (nat_lit 32903667)),(.ofNat (nat_lit 32935677)),true⟩,⟨(.ofNat (nat_lit 132331190823)),(.ofNat (nat_lit 132331222834)),true⟩,⟨(.ofNat (nat_lit 66140766992)),(.ofNat (nat_lit 66140799002)),true⟩,⟨(.ofNat (nat_lit 12987241567)),(.ofNat (nat_lit 12987273577)),true⟩,⟨(.ofNat (nat_lit 29385969176)),(.ofNat (nat_lit 29386001186)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1597792254695)),(.ofNat (nat_lit 1597792287748)),true⟩,⟨(.ofNat (nat_lit 768592336053)),(.ofNat (nat_lit 768592368577)),true⟩,⟨(.ofNat (nat_lit 147639717042)),(.ofNat (nat_lit 147639749152)),true⟩,⟨(.ofNat (nat_lit 328271463641)),(.ofNat (nat_lit 328271495872)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 149740771616639854843)),(.ofNat (nat_lit 149740771616639857563)),true⟩⟩

theorem page448 : Span 4480 4490 list448 total448 :=
  ⟨.link (by decide +kernel) Page448.sums4480 <|
    .link (by decide +kernel) Page448.sums4481 <|
    .link (by decide +kernel) Page448.sums4482 <|
    .link (by decide +kernel) Page448.sums4483 <|
    .link (by decide +kernel) Page448.sums4484 <|
    .link (by decide +kernel) Page448.sums4485 <|
    .link (by decide +kernel) Page448.sums4486 <|
    .link (by decide +kernel) Page448.sums4487 <|
    .link (by decide +kernel) Page448.sums4488 <|
    .link (by decide +kernel) Page448.sums4489 <| .nil 4490,
    by decide +kernel⟩

noncomputable def list452 : List Wide := [Page452.cells4520,Page452.cells4521,Page452.cells4522,Page452.cells4523,Page452.cells4524,Page452.cells4525,Page452.cells4526,Page452.cells4527,Page452.cells4528,Page452.cells4529]

noncomputable def total452 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2668919418)),(.ofNat (nat_lit 2668951430)),true⟩,⟨(.ofNat (nat_lit 7962471708)),(.ofNat (nat_lit 7962503718)),true⟩,⟨(.ofNat (nat_lit 197793304842879)),(.ofNat (nat_lit 197793304874889)),true⟩,⟨(.ofNat (nat_lit 71064550287426)),(.ofNat (nat_lit 71064550319437)),true⟩,⟨(.ofNat (nat_lit 15077851662670)),(.ofNat (nat_lit 15077851694680)),true⟩,⟨(.ofNat (nat_lit 26553898601540)),(.ofNat (nat_lit 26553898633552)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2947792718316472)),(.ofNat (nat_lit 2947792720630719)),true⟩,⟨(.ofNat (nat_lit 1053579773244076)),(.ofNat (nat_lit 1053579774164588)),true⟩,⟨(.ofNat (nat_lit 225320261276856)),(.ofNat (nat_lit 225320261515015)),true⟩,⟨(.ofNat (nat_lit 387381162626571)),(.ofNat (nat_lit 387381162996785)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 197214065)),(.ofNat (nat_lit 197246076)),true⟩,⟨(.ofNat (nat_lit 512263125)),(.ofNat (nat_lit 512295135)),true⟩,⟨(.ofNat (nat_lit 3155755455080)),(.ofNat (nat_lit 3155755487091)),true⟩,⟨(.ofNat (nat_lit 1449935008066)),(.ofNat (nat_lit 1449935040077)),true⟩,⟨(.ofNat (nat_lit 246355584245)),(.ofNat (nat_lit 246355616257)),true⟩,⟨(.ofNat (nat_lit 568228825048)),(.ofNat (nat_lit 568228857059)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 40678333214897)),(.ofNat (nat_lit 40678333284966)),true⟩,⟨(.ofNat (nat_lit 17961165055310)),(.ofNat (nat_lit 17961165104168)),true⟩,⟨(.ofNat (nat_lit 2910554727778)),(.ofNat (nat_lit 2910554762465)),true⟩,⟨(.ofNat (nat_lit 6727743877752)),(.ofNat (nat_lit 6727743915995)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 87179761304162612992)),(.ofNat (nat_lit 87179761304162615713)),true⟩⟩

theorem page452 : Span 4520 4530 list452 total452 :=
  ⟨.link (by decide +kernel) Page452.sums4520 <|
    .link (by decide +kernel) Page452.sums4521 <|
    .link (by decide +kernel) Page452.sums4522 <|
    .link (by decide +kernel) Page452.sums4523 <|
    .link (by decide +kernel) Page452.sums4524 <|
    .link (by decide +kernel) Page452.sums4525 <|
    .link (by decide +kernel) Page452.sums4526 <|
    .link (by decide +kernel) Page452.sums4527 <|
    .link (by decide +kernel) Page452.sums4528 <|
    .link (by decide +kernel) Page452.sums4529 <| .nil 4530,
    by decide +kernel⟩

noncomputable def list456 : List Wide := [Page456.cells4560,Page456.cells4561,Page456.cells4562,Page456.cells4563,Page456.cells4564,Page456.cells4565,Page456.cells4566,Page456.cells4567,Page456.cells4568,Page456.cells4569]

noncomputable def total456 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2812976790)),(.ofNat (nat_lit 2813008802)),true⟩,⟨(.ofNat (nat_lit 8150738390)),(.ofNat (nat_lit 8150770401)),true⟩,⟨(.ofNat (nat_lit 95457714773003)),(.ofNat (nat_lit 95457714805013)),true⟩,⟨(.ofNat (nat_lit 34265524585660)),(.ofNat (nat_lit 34265524617672)),true⟩,⟨(.ofNat (nat_lit 7546214770055)),(.ofNat (nat_lit 7546214802066)),true⟩,⟨(.ofNat (nat_lit 12966174253210)),(.ofNat (nat_lit 12966174285223)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1175642914552588)),(.ofNat (nat_lit 1175642915377686)),true⟩,⟨(.ofNat (nat_lit 422764006404716)),(.ofNat (nat_lit 422764006758165)),true⟩,⟨(.ofNat (nat_lit 93094718398068)),(.ofNat (nat_lit 93094718508111)),true⟩,⟨(.ofNat (nat_lit 157613671625298)),(.ofNat (nat_lit 157613671782994)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8651359)),(.ofNat (nat_lit 8683369)),true⟩,⟨(.ofNat (nat_lit 22584099)),(.ofNat (nat_lit 22616109)),true⟩,⟨(.ofNat (nat_lit 92447755512)),(.ofNat (nat_lit 92447787522)),true⟩,⟨(.ofNat (nat_lit 42712381746)),(.ofNat (nat_lit 42712413756)),true⟩,⟨(.ofNat (nat_lit 10077734837)),(.ofNat (nat_lit 10077766847)),true⟩,⟨(.ofNat (nat_lit 18879669852)),(.ofNat (nat_lit 18879701862)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1116845756288)),(.ofNat (nat_lit 1116845789033)),true⟩,⟨(.ofNat (nat_lit 495806691833)),(.ofNat (nat_lit 495806724178)),true⟩,⟨(.ofNat (nat_lit 114953097216)),(.ofNat (nat_lit 114953129304)),true⟩,⟨(.ofNat (nat_lit 210367566117)),(.ofNat (nat_lit 210367598272)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 159742657314131198924)),(.ofNat (nat_lit 159742657314131201644)),true⟩⟩

theorem page456 : Span 4560 4570 list456 total456 :=
  ⟨.link (by decide +kernel) Page456.sums4560 <|
    .link (by decide +kernel) Page456.sums4561 <|
    .link (by decide +kernel) Page456.sums4562 <|
    .link (by decide +kernel) Page456.sums4563 <|
    .link (by decide +kernel) Page456.sums4564 <|
    .link (by decide +kernel) Page456.sums4565 <|
    .link (by decide +kernel) Page456.sums4566 <|
    .link (by decide +kernel) Page456.sums4567 <|
    .link (by decide +kernel) Page456.sums4568 <|
    .link (by decide +kernel) Page456.sums4569 <| .nil 4570,
    by decide +kernel⟩

noncomputable def list460 : List Wide := [Page460.cells4600,Page460.cells4601,Page460.cells4602,Page460.cells4603,Page460.cells4604,Page460.cells4605,Page460.cells4606,Page460.cells4607,Page460.cells4608,Page460.cells4609]

noncomputable def total460 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3061310361)),(.ofNat (nat_lit 3061342372)),true⟩,⟨(.ofNat (nat_lit 8978632722)),(.ofNat (nat_lit 8978664734)),true⟩,⟨(.ofNat (nat_lit 129317181160097)),(.ofNat (nat_lit 129317181192107)),true⟩,⟨(.ofNat (nat_lit 46658731564921)),(.ofNat (nat_lit 46658731596931)),true⟩,⟨(.ofNat (nat_lit 10125353563314)),(.ofNat (nat_lit 10125353595325)),true⟩,⟨(.ofNat (nat_lit 17667826930616)),(.ofNat (nat_lit 17667826962629)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1693837373571135)),(.ofNat (nat_lit 1693837374792440)),true⟩,⟨(.ofNat (nat_lit 609731454508411)),(.ofNat (nat_lit 609731455016829)),true⟩,⟨(.ofNat (nat_lit 132730716128482)),(.ofNat (nat_lit 132730716274395)),true⟩,⟨(.ofNat (nat_lit 226920390220804)),(.ofNat (nat_lit 226920390437743)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 30979720)),(.ofNat (nat_lit 31011730)),true⟩,⟨(.ofNat (nat_lit 80439727)),(.ofNat (nat_lit 80471737)),true⟩,⟨(.ofNat (nat_lit 278885125314)),(.ofNat (nat_lit 278885157324)),true⟩,⟨(.ofNat (nat_lit 131585199444)),(.ofNat (nat_lit 131585231454)),true⟩,⟨(.ofNat (nat_lit 28739908812)),(.ofNat (nat_lit 28739940822)),true⟩,⟨(.ofNat (nat_lit 57680112221)),(.ofNat (nat_lit 57680144231)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3304445475935)),(.ofNat (nat_lit 3304445510133)),true⟩,⟨(.ofNat (nat_lit 1495084385904)),(.ofNat (nat_lit 1495084418921)),true⟩,⟨(.ofNat (nat_lit 319614754114)),(.ofNat (nat_lit 319614786341)),true⟩,⟨(.ofNat (nat_lit 627063027285)),(.ofNat (nat_lit 627063059720)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 150124758339630706499)),(.ofNat (nat_lit 150124758339630709222)),true⟩⟩

theorem page460 : Span 4600 4610 list460 total460 :=
  ⟨.link (by decide +kernel) Page460.sums4600 <|
    .link (by decide +kernel) Page460.sums4601 <|
    .link (by decide +kernel) Page460.sums4602 <|
    .link (by decide +kernel) Page460.sums4603 <|
    .link (by decide +kernel) Page460.sums4604 <|
    .link (by decide +kernel) Page460.sums4605 <|
    .link (by decide +kernel) Page460.sums4606 <|
    .link (by decide +kernel) Page460.sums4607 <|
    .link (by decide +kernel) Page460.sums4608 <|
    .link (by decide +kernel) Page460.sums4609 <| .nil 4610,
    by decide +kernel⟩

noncomputable def list464 : List Wide := [Page464.cells4640,Page464.cells4641,Page464.cells4642,Page464.cells4643,Page464.cells4644,Page464.cells4645,Page464.cells4646,Page464.cells4647,Page464.cells4648,Page464.cells4649]

noncomputable def total464 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4036541327)),(.ofNat (nat_lit 4036573339)),true⟩,⟨(.ofNat (nat_lit 11429508722)),(.ofNat (nat_lit 11429540735)),true⟩,⟨(.ofNat (nat_lit 98315667546533)),(.ofNat (nat_lit 98315667578545)),true⟩,⟨(.ofNat (nat_lit 34831869142361)),(.ofNat (nat_lit 34831869174372)),true⟩,⟨(.ofNat (nat_lit 7826896843520)),(.ofNat (nat_lit 7826896875531)),true⟩,⟨(.ofNat (nat_lit 12980707248440)),(.ofNat (nat_lit 12980707280453)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 997300031766568)),(.ofNat (nat_lit 997300032396286)),true⟩,⟨(.ofNat (nat_lit 357845327414957)),(.ofNat (nat_lit 357845327699312)),true⟩,⟨(.ofNat (nat_lit 80367812956211)),(.ofNat (nat_lit 80367813051879)),true⟩,⟨(.ofNat (nat_lit 132901602013626)),(.ofNat (nat_lit 132901602145908)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2834)),(.ofNat (nat_lit 34844)),true⟩,⟨(.ofNat (nat_lit 37066)),(.ofNat (nat_lit 69076)),true⟩,⟨(.ofNat (nat_lit 671283479)),(.ofNat (nat_lit 671315489)),true⟩,⟨(.ofNat (nat_lit 282638041)),(.ofNat (nat_lit 282670051)),true⟩,⟨(.ofNat (nat_lit 76191446)),(.ofNat (nat_lit 76223456)),true⟩,⟨(.ofNat (nat_lit 123538323)),(.ofNat (nat_lit 123570333)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8267480338)),(.ofNat (nat_lit 8267512352)),true⟩,⟨(.ofNat (nat_lit 3372553260)),(.ofNat (nat_lit 3372585272)),true⟩,⟨(.ofNat (nat_lit 894242391)),(.ofNat (nat_lit 894274401)),true⟩,⟨(.ofNat (nat_lit 1425661965)),(.ofNat (nat_lit 1425693976)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234333219648465261707)),(.ofNat (nat_lit 234333219648465264428)),true⟩⟩

theorem page464 : Span 4640 4650 list464 total464 :=
  ⟨.link (by decide +kernel) Page464.sums4640 <|
    .link (by decide +kernel) Page464.sums4641 <|
    .link (by decide +kernel) Page464.sums4642 <|
    .link (by decide +kernel) Page464.sums4643 <|
    .link (by decide +kernel) Page464.sums4644 <|
    .link (by decide +kernel) Page464.sums4645 <|
    .link (by decide +kernel) Page464.sums4646 <|
    .link (by decide +kernel) Page464.sums4647 <|
    .link (by decide +kernel) Page464.sums4648 <|
    .link (by decide +kernel) Page464.sums4649 <| .nil 4650,
    by decide +kernel⟩

noncomputable def list468 : List Wide := [Page468.cells4680,Page468.cells4681,Page468.cells4682,Page468.cells4683,Page468.cells4684,Page468.cells4685,Page468.cells4686,Page468.cells4687,Page468.cells4688,Page468.cells4689]

noncomputable def total468 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3982236024)),(.ofNat (nat_lit 3982268037)),true⟩,⟨(.ofNat (nat_lit 11324116143)),(.ofNat (nat_lit 11324148156)),true⟩,⟨(.ofNat (nat_lit 118066562675406)),(.ofNat (nat_lit 118066562707417)),true⟩,⟨(.ofNat (nat_lit 41702144717122)),(.ofNat (nat_lit 41702144749134)),true⟩,⟨(.ofNat (nat_lit 9362652265798)),(.ofNat (nat_lit 9362652297809)),true⟩,⟨(.ofNat (nat_lit 15440076418403)),(.ofNat (nat_lit 15440076450414)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1265526285153327)),(.ofNat (nat_lit 1265526285973722)),true⟩,⟨(.ofNat (nat_lit 452360681567717)),(.ofNat (nat_lit 452360681927239)),true⟩,⟨(.ofNat (nat_lit 101332647363030)),(.ofNat (nat_lit 101332647476836)),true⟩,⟨(.ofNat (nat_lit 167039799657951)),(.ofNat (nat_lit 167039799818956)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7914275)),(.ofNat (nat_lit 7946285)),true⟩,⟨(.ofNat (nat_lit 20535384)),(.ofNat (nat_lit 20567394)),true⟩,⟨(.ofNat (nat_lit 69705821293)),(.ofNat (nat_lit 69705853303)),true⟩,⟨(.ofNat (nat_lit 29787153677)),(.ofNat (nat_lit 29787185687)),true⟩,⟨(.ofNat (nat_lit 8050828919)),(.ofNat (nat_lit 8050860929)),true⟩,⟨(.ofNat (nat_lit 12862487836)),(.ofNat (nat_lit 12862519846)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 794024740160)),(.ofNat (nat_lit 794024772649)),true⟩,⟨(.ofNat (nat_lit 326412149106)),(.ofNat (nat_lit 326412181319)),true⟩,⟨(.ofNat (nat_lit 86491206838)),(.ofNat (nat_lit 86491238902)),true⟩,⟨(.ofNat (nat_lit 134972965609)),(.ofNat (nat_lit 134972997705)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 213979675541606300743)),(.ofNat (nat_lit 213979675541606303465)),true⟩⟩

theorem page468 : Span 4680 4690 list468 total468 :=
  ⟨.link (by decide +kernel) Page468.sums4680 <|
    .link (by decide +kernel) Page468.sums4681 <|
    .link (by decide +kernel) Page468.sums4682 <|
    .link (by decide +kernel) Page468.sums4683 <|
    .link (by decide +kernel) Page468.sums4684 <|
    .link (by decide +kernel) Page468.sums4685 <|
    .link (by decide +kernel) Page468.sums4686 <|
    .link (by decide +kernel) Page468.sums4687 <|
    .link (by decide +kernel) Page468.sums4688 <|
    .link (by decide +kernel) Page468.sums4689 <| .nil 4690,
    by decide +kernel⟩

noncomputable def list472 : List Wide := [Page472.cells4720,Page472.cells4721,Page472.cells4722,Page472.cells4723,Page472.cells4724,Page472.cells4725,Page472.cells4726,Page472.cells4727,Page472.cells4728,Page472.cells4729]

noncomputable def total472 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4559052588)),(.ofNat (nat_lit 4559084599)),true⟩,⟨(.ofNat (nat_lit 13235333810)),(.ofNat (nat_lit 13235365822)),true⟩,⟨(.ofNat (nat_lit 178214703428919)),(.ofNat (nat_lit 178214703460934)),true⟩,⟨(.ofNat (nat_lit 63744859314586)),(.ofNat (nat_lit 63744859346601)),true⟩,⟨(.ofNat (nat_lit 14153133632841)),(.ofNat (nat_lit 14153133664855)),true⟩,⟨(.ofNat (nat_lit 23902386713916)),(.ofNat (nat_lit 23902386745926)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2208736672195946)),(.ofNat (nat_lit 2208736673720539)),true⟩,⟨(.ofNat (nat_lit 791708686501357)),(.ofNat (nat_lit 791708687136281)),true⟩,⟨(.ofNat (nat_lit 175203284025389)),(.ofNat (nat_lit 175203284204099)),true⟩,⟨(.ofNat (nat_lit 293179433282245)),(.ofNat (nat_lit 293179433548848)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 48843942)),(.ofNat (nat_lit 48875952)),true⟩,⟨(.ofNat (nat_lit 126993163)),(.ofNat (nat_lit 127025173)),true⟩,⟨(.ofNat (nat_lit 489561073842)),(.ofNat (nat_lit 489561105852)),true⟩,⟨(.ofNat (nat_lit 215650480170)),(.ofNat (nat_lit 215650512180)),true⟩,⟨(.ofNat (nat_lit 55758619333)),(.ofNat (nat_lit 55758651343)),true⟩,⟨(.ofNat (nat_lit 91897882406)),(.ofNat (nat_lit 91897914416)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5679389262009)),(.ofNat (nat_lit 5679389297608)),true⟩,⟨(.ofNat (nat_lit 2403353240042)),(.ofNat (nat_lit 2403353273609)),true⟩,⟨(.ofNat (nat_lit 609470949629)),(.ofNat (nat_lit 609470982037)),true⟩,⟨(.ofNat (nat_lit 980844988549)),(.ofNat (nat_lit 980845021200)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 189308919847845306047)),(.ofNat (nat_lit 189308919847845308767)),true⟩⟩

theorem page472 : Span 4720 4730 list472 total472 :=
  ⟨.link (by decide +kernel) Page472.sums4720 <|
    .link (by decide +kernel) Page472.sums4721 <|
    .link (by decide +kernel) Page472.sums4722 <|
    .link (by decide +kernel) Page472.sums4723 <|
    .link (by decide +kernel) Page472.sums4724 <|
    .link (by decide +kernel) Page472.sums4725 <|
    .link (by decide +kernel) Page472.sums4726 <|
    .link (by decide +kernel) Page472.sums4727 <|
    .link (by decide +kernel) Page472.sums4728 <|
    .link (by decide +kernel) Page472.sums4729 <| .nil 4730,
    by decide +kernel⟩

noncomputable def list476 : List Wide := [Page476.cells4760,Page476.cells4761,Page476.cells4762,Page476.cells4763,Page476.cells4764,Page476.cells4765,Page476.cells4766,Page476.cells4767,Page476.cells4768,Page476.cells4769]

noncomputable def total476 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3378607643)),(.ofNat (nat_lit 3378639656)),true⟩,⟨(.ofNat (nat_lit 9951822286)),(.ofNat (nat_lit 9951854296)),true⟩,⟨(.ofNat (nat_lit 176464744677700)),(.ofNat (nat_lit 176464744709712)),true⟩,⟨(.ofNat (nat_lit 63339284623303)),(.ofNat (nat_lit 63339284655315)),true⟩,⟨(.ofNat (nat_lit 13769983800664)),(.ofNat (nat_lit 13769983832677)),true⟩,⟨(.ofNat (nat_lit 23774875539586)),(.ofNat (nat_lit 23774875571596)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2423114198656168)),(.ofNat (nat_lit 2423114200449253)),true⟩,⟨(.ofNat (nat_lit 867783924638901)),(.ofNat (nat_lit 867783925367691)),true⟩,⟨(.ofNat (nat_lit 188923843229372)),(.ofNat (nat_lit 188923843426883)),true⟩,⟨(.ofNat (nat_lit 320672804530331)),(.ofNat (nat_lit 320672804830517)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 88792500)),(.ofNat (nat_lit 88824510)),true⟩,⟨(.ofNat (nat_lit 230598463)),(.ofNat (nat_lit 230630473)),true⟩,⟨(.ofNat (nat_lit 1092257164767)),(.ofNat (nat_lit 1092257196777)),true⟩,⟨(.ofNat (nat_lit 494887494667)),(.ofNat (nat_lit 494887526677)),true⟩,⟨(.ofNat (nat_lit 113313028925)),(.ofNat (nat_lit 113313060935)),true⟩,⟨(.ofNat (nat_lit 205304959629)),(.ofNat (nat_lit 205304991639)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13479389242775)),(.ofNat (nat_lit 13479389284421)),true⟩,⟨(.ofNat (nat_lit 5863366911740)),(.ofNat (nat_lit 5863366948007)),true⟩,⟨(.ofNat (nat_lit 1314527084230)),(.ofNat (nat_lit 1314527117192)),true⟩,⟨(.ofNat (nat_lit 2327440922355)),(.ofNat (nat_lit 2327440956057)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 133972909979378188416)),(.ofNat (nat_lit 133972909979378191136)),true⟩⟩

theorem page476 : Span 4760 4770 list476 total476 :=
  ⟨.link (by decide +kernel) Page476.sums4760 <|
    .link (by decide +kernel) Page476.sums4761 <|
    .link (by decide +kernel) Page476.sums4762 <|
    .link (by decide +kernel) Page476.sums4763 <|
    .link (by decide +kernel) Page476.sums4764 <|
    .link (by decide +kernel) Page476.sums4765 <|
    .link (by decide +kernel) Page476.sums4766 <|
    .link (by decide +kernel) Page476.sums4767 <|
    .link (by decide +kernel) Page476.sums4768 <|
    .link (by decide +kernel) Page476.sums4769 <| .nil 4770,
    by decide +kernel⟩

noncomputable def list480 : List Wide := [Page480.cells4800,Page480.cells4801,Page480.cells4802,Page480.cells4803,Page480.cells4804,Page480.cells4805,Page480.cells4806,Page480.cells4807,Page480.cells4808,Page480.cells4809]

noncomputable def total480 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2681893705)),(.ofNat (nat_lit 2681925716)),true⟩,⟨(.ofNat (nat_lit 7916103513)),(.ofNat (nat_lit 7916135524)),true⟩,⟨(.ofNat (nat_lit 142191413512547)),(.ofNat (nat_lit 142191413544558)),true⟩,⟨(.ofNat (nat_lit 51081683869832)),(.ofNat (nat_lit 51081683901843)),true⟩,⟨(.ofNat (nat_lit 11023764481781)),(.ofNat (nat_lit 11023764513791)),true⟩,⟨(.ofNat (nat_lit 19123516632722)),(.ofNat (nat_lit 19123516664733)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1935085348737850)),(.ofNat (nat_lit 1935085350179391)),true⟩,⟨(.ofNat (nat_lit 693354782134043)),(.ofNat (nat_lit 693354782724197)),true⟩,⟨(.ofNat (nat_lit 150169947583848)),(.ofNat (nat_lit 150169947748014)),true⟩,⟨(.ofNat (nat_lit 255772662198660)),(.ofNat (nat_lit 255772662445116)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 80312848)),(.ofNat (nat_lit 80344858)),true⟩,⟨(.ofNat (nat_lit 208308838)),(.ofNat (nat_lit 208340848)),true⟩,⟨(.ofNat (nat_lit 939698098648)),(.ofNat (nat_lit 939698130659)),true⟩,⟨(.ofNat (nat_lit 419700317775)),(.ofNat (nat_lit 419700349785)),true⟩,⟨(.ofNat (nat_lit 86718830461)),(.ofNat (nat_lit 86718862471)),true⟩,⟨(.ofNat (nat_lit 167146697685)),(.ofNat (nat_lit 167146729696)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11400992344220)),(.ofNat (nat_lit 11400992386024)),true⟩,⟨(.ofNat (nat_lit 4876368440771)),(.ofNat (nat_lit 4876368476988)),true⟩,⟨(.ofNat (nat_lit 974562749685)),(.ofNat (nat_lit 974562782527)),true⟩,⟨(.ofNat (nat_lit 1847633509715)),(.ofNat (nat_lit 1847633543301)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 113182872415872758852)),(.ofNat (nat_lit 113182872415872761572)),true⟩⟩

theorem page480 : Span 4800 4810 list480 total480 :=
  ⟨.link (by decide +kernel) Page480.sums4800 <|
    .link (by decide +kernel) Page480.sums4801 <|
    .link (by decide +kernel) Page480.sums4802 <|
    .link (by decide +kernel) Page480.sums4803 <|
    .link (by decide +kernel) Page480.sums4804 <|
    .link (by decide +kernel) Page480.sums4805 <|
    .link (by decide +kernel) Page480.sums4806 <|
    .link (by decide +kernel) Page480.sums4807 <|
    .link (by decide +kernel) Page480.sums4808 <|
    .link (by decide +kernel) Page480.sums4809 <| .nil 4810,
    by decide +kernel⟩

noncomputable def list484 : List Wide := [Page484.cells4840,Page484.cells4841,Page484.cells4842,Page484.cells4843,Page484.cells4844,Page484.cells4845,Page484.cells4846,Page484.cells4847,Page484.cells4848,Page484.cells4849]

noncomputable def total484 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1843473241)),(.ofNat (nat_lit 1843505251)),true⟩,⟨(.ofNat (nat_lit 5474425230)),(.ofNat (nat_lit 5474457242)),true⟩,⟨(.ofNat (nat_lit 114820577223738)),(.ofNat (nat_lit 114820577255748)),true⟩,⟨(.ofNat (nat_lit 41055657397327)),(.ofNat (nat_lit 41055657429339)),true⟩,⟨(.ofNat (nat_lit 8812537802968)),(.ofNat (nat_lit 8812537834978)),true⟩,⟨(.ofNat (nat_lit 15325790921477)),(.ofNat (nat_lit 15325790953487)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1594884887072321)),(.ofNat (nat_lit 1594884888278547)),true⟩,⟨(.ofNat (nat_lit 569980155659634)),(.ofNat (nat_lit 569980156155015)),true⟩,⟨(.ofNat (nat_lit 122986951519238)),(.ofNat (nat_lit 122986951660459)),true⟩,⟨(.ofNat (nat_lit 210036282387003)),(.ofNat (nat_lit 210036282596921)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 56449474)),(.ofNat (nat_lit 56481484)),true⟩,⟨(.ofNat (nat_lit 146464137)),(.ofNat (nat_lit 146496147)),true⟩,⟨(.ofNat (nat_lit 690813683771)),(.ofNat (nat_lit 690813715781)),true⟩,⟨(.ofNat (nat_lit 301174549851)),(.ofNat (nat_lit 301174581861)),true⟩,⟨(.ofNat (nat_lit 58184582007)),(.ofNat (nat_lit 58184614019)),true⟩,⟨(.ofNat (nat_lit 121958610266)),(.ofNat (nat_lit 121958642276)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8552064093326)),(.ofNat (nat_lit 8552064134844)),true⟩,⟨(.ofNat (nat_lit 3557919206525)),(.ofNat (nat_lit 3557919242463)),true⟩,⟨(.ofNat (nat_lit 659731856883)),(.ofNat (nat_lit 659731889611)),true⟩,⟨(.ofNat (nat_lit 1367803029203)),(.ofNat (nat_lit 1367803062699)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 78958545287965179941)),(.ofNat (nat_lit 78958545287965182661)),true⟩⟩

theorem page484 : Span 4840 4850 list484 total484 :=
  ⟨.link (by decide +kernel) Page484.sums4840 <|
    .link (by decide +kernel) Page484.sums4841 <|
    .link (by decide +kernel) Page484.sums4842 <|
    .link (by decide +kernel) Page484.sums4843 <|
    .link (by decide +kernel) Page484.sums4844 <|
    .link (by decide +kernel) Page484.sums4845 <|
    .link (by decide +kernel) Page484.sums4846 <|
    .link (by decide +kernel) Page484.sums4847 <|
    .link (by decide +kernel) Page484.sums4848 <|
    .link (by decide +kernel) Page484.sums4849 <| .nil 4850,
    by decide +kernel⟩

noncomputable def list488 : List Wide := [Page488.cells4880,Page488.cells4881,Page488.cells4882,Page488.cells4883,Page488.cells4884,Page488.cells4885,Page488.cells4886,Page488.cells4887,Page488.cells4888,Page488.cells4889]

noncomputable def total488 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1868441320)),(.ofNat (nat_lit 1868473330)),true⟩,⟨(.ofNat (nat_lit 5556295468)),(.ofNat (nat_lit 5556327478)),true⟩,⟨(.ofNat (nat_lit 125448337208363)),(.ofNat (nat_lit 125448337240374)),true⟩,⟨(.ofNat (nat_lit 44732104281682)),(.ofNat (nat_lit 44732104313694)),true⟩,⟨(.ofNat (nat_lit 9597493728121)),(.ofNat (nat_lit 9597493760132)),true⟩,⟨(.ofNat (nat_lit 16592528469758)),(.ofNat (nat_lit 16592528501769)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1743928607948458)),(.ofNat (nat_lit 1743928609270694)),true⟩,⟨(.ofNat (nat_lit 621890384736746)),(.ofNat (nat_lit 621890385276233)),true⟩,⟨(.ofNat (nat_lit 134109070354665)),(.ofNat (nat_lit 134109070506152)),true⟩,⟨(.ofNat (nat_lit 228187511811575)),(.ofNat (nat_lit 228187512037579)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 97457878)),(.ofNat (nat_lit 97489888)),true⟩,⟨(.ofNat (nat_lit 252354004)),(.ofNat (nat_lit 252386014)),true⟩,⟨(.ofNat (nat_lit 1208882784774)),(.ofNat (nat_lit 1208882816784)),true⟩,⟨(.ofNat (nat_lit 494708574847)),(.ofNat (nat_lit 494708606857)),true⟩,⟨(.ofNat (nat_lit 97539182086)),(.ofNat (nat_lit 97539214096)),true⟩,⟨(.ofNat (nat_lit 186251294028)),(.ofNat (nat_lit 186251326040)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 14650248100118)),(.ofNat (nat_lit 14650248148412)),true⟩,⟨(.ofNat (nat_lit 5715014845532)),(.ofNat (nat_lit 5715014883811)),true⟩,⟨(.ofNat (nat_lit 1069702991575)),(.ofNat (nat_lit 1069703024728)),true⟩,⟨(.ofNat (nat_lit 2029989996258)),(.ofNat (nat_lit 2029990030439)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 72853299620878920908)),(.ofNat (nat_lit 72853299620878923628)),true⟩⟩

theorem page488 : Span 4880 4890 list488 total488 :=
  ⟨.link (by decide +kernel) Page488.sums4880 <|
    .link (by decide +kernel) Page488.sums4881 <|
    .link (by decide +kernel) Page488.sums4882 <|
    .link (by decide +kernel) Page488.sums4883 <|
    .link (by decide +kernel) Page488.sums4884 <|
    .link (by decide +kernel) Page488.sums4885 <|
    .link (by decide +kernel) Page488.sums4886 <|
    .link (by decide +kernel) Page488.sums4887 <|
    .link (by decide +kernel) Page488.sums4888 <|
    .link (by decide +kernel) Page488.sums4889 <| .nil 4890,
    by decide +kernel⟩

noncomputable def list492 : List Wide := [Page492.cells4920,Page492.cells4921,Page492.cells4922,Page492.cells4923,Page492.cells4924,Page492.cells4925,Page492.cells4926,Page492.cells4927,Page492.cells4928,Page492.cells4929]

noncomputable def total492 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2211402972)),(.ofNat (nat_lit 2211434982)),true⟩,⟨(.ofNat (nat_lit 6629423495)),(.ofNat (nat_lit 6629455505)),true⟩,⟨(.ofNat (nat_lit 184859431930280)),(.ofNat (nat_lit 184859431962291)),true⟩,⟨(.ofNat (nat_lit 65783600781142)),(.ofNat (nat_lit 65783600813153)),true⟩,⟨(.ofNat (nat_lit 14085370332075)),(.ofNat (nat_lit 14085370364085)),true⟩,⟨(.ofNat (nat_lit 24299844940670)),(.ofNat (nat_lit 24299844972680)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2738813472805496)),(.ofNat (nat_lit 2738813474964389)),true⟩,⟨(.ofNat (nat_lit 972909424557071)),(.ofNat (nat_lit 972909425413413)),true⟩,⟨(.ofNat (nat_lit 209250746213235)),(.ofNat (nat_lit 209250746437221)),true⟩,⟨(.ofNat (nat_lit 355270017335946)),(.ofNat (nat_lit 355270017680146)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 177592682)),(.ofNat (nat_lit 177624692)),true⟩,⟨(.ofNat (nat_lit 460352861)),(.ofNat (nat_lit 460384871)),true⟩,⟨(.ofNat (nat_lit 2693689838509)),(.ofNat (nat_lit 2693689870519)),true⟩,⟨(.ofNat (nat_lit 1072137243825)),(.ofNat (nat_lit 1072137275835)),true⟩,⟨(.ofNat (nat_lit 206669077196)),(.ofNat (nat_lit 206669109207)),true⟩,⟨(.ofNat (nat_lit 381298786355)),(.ofNat (nat_lit 381298818366)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 33352137079949)),(.ofNat (nat_lit 33352137150480)),true⟩,⟨(.ofNat (nat_lit 12656551404270)),(.ofNat (nat_lit 12656551450703)),true⟩,⟨(.ofNat (nat_lit 2300396205938)),(.ofNat (nat_lit 2300396240491)),true⟩,⟨(.ofNat (nat_lit 4246479281877)),(.ofNat (nat_lit 4246479318596)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73189312490828651334)),(.ofNat (nat_lit 73189312490828654056)),true⟩⟩

theorem page492 : Span 4920 4930 list492 total492 :=
  ⟨.link (by decide +kernel) Page492.sums4920 <|
    .link (by decide +kernel) Page492.sums4921 <|
    .link (by decide +kernel) Page492.sums4922 <|
    .link (by decide +kernel) Page492.sums4923 <|
    .link (by decide +kernel) Page492.sums4924 <|
    .link (by decide +kernel) Page492.sums4925 <|
    .link (by decide +kernel) Page492.sums4926 <|
    .link (by decide +kernel) Page492.sums4927 <|
    .link (by decide +kernel) Page492.sums4928 <|
    .link (by decide +kernel) Page492.sums4929 <| .nil 4930,
    by decide +kernel⟩

noncomputable def list496 : List Wide := [Page496.cells4960,Page496.cells4961,Page496.cells4962,Page496.cells4963,Page496.cells4964,Page496.cells4965,Page496.cells4966,Page496.cells4967,Page496.cells4968,Page496.cells4969]

noncomputable def total496 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2412419884)),(.ofNat (nat_lit 2412451895)),true⟩,⟨(.ofNat (nat_lit 7295914890)),(.ofNat (nat_lit 7295946900)),true⟩,⟨(.ofNat (nat_lit 264075477896906)),(.ofNat (nat_lit 264075477928917)),true⟩,⟨(.ofNat (nat_lit 93014048761809)),(.ofNat (nat_lit 93014048793819)),true⟩,⟨(.ofNat (nat_lit 20123270120204)),(.ofNat (nat_lit 20123270152215)),true⟩,⟨(.ofNat (nat_lit 34265627215059)),(.ofNat (nat_lit 34265627247070)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4099183500426434)),(.ofNat (nat_lit 4099183503701740)),true⟩,⟨(.ofNat (nat_lit 1446505287290247)),(.ofNat (nat_lit 1446505288566744)),true⟩,⟨(.ofNat (nat_lit 313152726418517)),(.ofNat (nat_lit 313152726740877)),true⟩,⟨(.ofNat (nat_lit 527555892305003)),(.ofNat (nat_lit 527555892807796)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 526779972)),(.ofNat (nat_lit 526811983)),true⟩,⟨(.ofNat (nat_lit 1363380739)),(.ofNat (nat_lit 1363412749)),true⟩,⟨(.ofNat (nat_lit 6562096590027)),(.ofNat (nat_lit 6562096622038)),true⟩,⟨(.ofNat (nat_lit 2406718607714)),(.ofNat (nat_lit 2406718639724)),true⟩,⟨(.ofNat (nat_lit 553743666623)),(.ofNat (nat_lit 553743698633)),true⟩,⟨(.ofNat (nat_lit 941657069680)),(.ofNat (nat_lit 941657101691)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 79477025090793)),(.ofNat (nat_lit 79477025226780)),true⟩,⟨(.ofNat (nat_lit 27425716067097)),(.ofNat (nat_lit 27425716133902)),true⟩,⟨(.ofNat (nat_lit 6052268198696)),(.ofNat (nat_lit 6052268238241)),true⟩,⟨(.ofNat (nat_lit 10110238946096)),(.ofNat (nat_lit 10110238990656)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 66733847380739049581)),(.ofNat (nat_lit 66733847380739052301)),true⟩⟩

theorem page496 : Span 4960 4970 list496 total496 :=
  ⟨.link (by decide +kernel) Page496.sums4960 <|
    .link (by decide +kernel) Page496.sums4961 <|
    .link (by decide +kernel) Page496.sums4962 <|
    .link (by decide +kernel) Page496.sums4963 <|
    .link (by decide +kernel) Page496.sums4964 <|
    .link (by decide +kernel) Page496.sums4965 <|
    .link (by decide +kernel) Page496.sums4966 <|
    .link (by decide +kernel) Page496.sums4967 <|
    .link (by decide +kernel) Page496.sums4968 <|
    .link (by decide +kernel) Page496.sums4969 <| .nil 4970,
    by decide +kernel⟩

noncomputable def list500 : List Wide := [Page500.cells5000,Page500.cells5001,Page500.cells5002,Page500.cells5003,Page500.cells5004,Page500.cells5005,Page500.cells5006,Page500.cells5007,Page500.cells5008,Page500.cells5009]

noncomputable def total500 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2701017414)),(.ofNat (nat_lit 2701049425)),true⟩,⟨(.ofNat (nat_lit 8220116930)),(.ofNat (nat_lit 8220148941)),true⟩,⟨(.ofNat (nat_lit 388753728839780)),(.ofNat (nat_lit 388753728871790)),true⟩,⟨(.ofNat (nat_lit 136528903841326)),(.ofNat (nat_lit 136528903873337)),true⟩,⟨(.ofNat (nat_lit 29473121223812)),(.ofNat (nat_lit 29473121255823)),true⟩,⟨(.ofNat (nat_lit 49928998776427)),(.ofNat (nat_lit 49928998808439)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6431387235320643)),(.ofNat (nat_lit 6431387240697483)),true⟩,⟨(.ofNat (nat_lit 2260412093478303)),(.ofNat (nat_lit 2260412095532255)),true⟩,⟨(.ofNat (nat_lit 487816653953106)),(.ofNat (nat_lit 487816654451856)),true⟩,⟨(.ofNat (nat_lit 819176793078076)),(.ofNat (nat_lit 819176793866782)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 486362635)),(.ofNat (nat_lit 486394645)),true⟩,⟨(.ofNat (nat_lit 1260397589)),(.ofNat (nat_lit 1260429602)),true⟩,⟨(.ofNat (nat_lit 9829191566305)),(.ofNat (nat_lit 9829191598315)),true⟩,⟨(.ofNat (nat_lit 3326220250283)),(.ofNat (nat_lit 3326220282294)),true⟩,⟨(.ofNat (nat_lit 758722426881)),(.ofNat (nat_lit 758722458893)),true⟩,⟨(.ofNat (nat_lit 1151258437285)),(.ofNat (nat_lit 1151258469295)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 126630229243382)),(.ofNat (nat_lit 126630229454156)),true⟩,⟨(.ofNat (nat_lit 40176736008134)),(.ofNat (nat_lit 40176736094915)),true⟩,⟨(.ofNat (nat_lit 8676877899080)),(.ofNat (nat_lit 8676877942588)),true⟩,⟨(.ofNat (nat_lit 13032955195704)),(.ofNat (nat_lit 13032955244914)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 61295906826386957133)),(.ofNat (nat_lit 61295906826386959853)),true⟩⟩

theorem page500 : Span 5000 5010 list500 total500 :=
  ⟨.link (by decide +kernel) Page500.sums5000 <|
    .link (by decide +kernel) Page500.sums5001 <|
    .link (by decide +kernel) Page500.sums5002 <|
    .link (by decide +kernel) Page500.sums5003 <|
    .link (by decide +kernel) Page500.sums5004 <|
    .link (by decide +kernel) Page500.sums5005 <|
    .link (by decide +kernel) Page500.sums5006 <|
    .link (by decide +kernel) Page500.sums5007 <|
    .link (by decide +kernel) Page500.sums5008 <|
    .link (by decide +kernel) Page500.sums5009 <| .nil 5010,
    by decide +kernel⟩

noncomputable def list504 : List Wide := [Page504.cells5040,Page504.cells5041,Page504.cells5042,Page504.cells5043,Page504.cells5044,Page504.cells5045,Page504.cells5046,Page504.cells5047,Page504.cells5048,Page504.cells5049]

noncomputable def total504 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3028341926)),(.ofNat (nat_lit 3028373936)),true⟩,⟨(.ofNat (nat_lit 9220724491)),(.ofNat (nat_lit 9220756501)),true⟩,⟨(.ofNat (nat_lit 439644322095267)),(.ofNat (nat_lit 439644322127277)),true⟩,⟨(.ofNat (nat_lit 154086150610640)),(.ofNat (nat_lit 154086150642651)),true⟩,⟨(.ofNat (nat_lit 33311441721808)),(.ofNat (nat_lit 33311441753819)),true⟩,⟨(.ofNat (nat_lit 56212445192785)),(.ofNat (nat_lit 56212445224795)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7223724799447380)),(.ofNat (nat_lit 7223724805467360)),true⟩,⟨(.ofNat (nat_lit 2535919158266586)),(.ofNat (nat_lit 2535919160562227)),true⟩,⟨(.ofNat (nat_lit 547681675621594)),(.ofNat (nat_lit 547681676176710)),true⟩,⟨(.ofNat (nat_lit 917772997202445)),(.ofNat (nat_lit 917772998080829)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 453204683)),(.ofNat (nat_lit 453236693)),true⟩,⟨(.ofNat (nat_lit 1174446884)),(.ofNat (nat_lit 1174478896)),true⟩,⟨(.ofNat (nat_lit 9487722601309)),(.ofNat (nat_lit 9487722633321)),true⟩,⟨(.ofNat (nat_lit 3008434516127)),(.ofNat (nat_lit 3008434548139)),true⟩,⟨(.ofNat (nat_lit 712549348450)),(.ofNat (nat_lit 712549380461)),true⟩,⟨(.ofNat (nat_lit 996651782656)),(.ofNat (nat_lit 996651814667)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 121678012888902)),(.ofNat (nat_lit 121678013093055)),true⟩,⟨(.ofNat (nat_lit 36060157514199)),(.ofNat (nat_lit 36060157595188)),true⟩,⟨(.ofNat (nat_lit 8026654444526)),(.ofNat (nat_lit 8026654487056)),true⟩,⟨(.ofNat (nat_lit 11110714380187)),(.ofNat (nat_lit 11110714426683)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 67310405838051980618)),(.ofNat (nat_lit 67310405838051983338)),true⟩⟩

theorem page504 : Span 5040 5050 list504 total504 :=
  ⟨.link (by decide +kernel) Page504.sums5040 <|
    .link (by decide +kernel) Page504.sums5041 <|
    .link (by decide +kernel) Page504.sums5042 <|
    .link (by decide +kernel) Page504.sums5043 <|
    .link (by decide +kernel) Page504.sums5044 <|
    .link (by decide +kernel) Page504.sums5045 <|
    .link (by decide +kernel) Page504.sums5046 <|
    .link (by decide +kernel) Page504.sums5047 <|
    .link (by decide +kernel) Page504.sums5048 <|
    .link (by decide +kernel) Page504.sums5049 <| .nil 5050,
    by decide +kernel⟩

noncomputable def list508 : List Wide := [Page508.cells5080,Page508.cells5081,Page508.cells5082,Page508.cells5083,Page508.cells5084,Page508.cells5085,Page508.cells5086,Page508.cells5087,Page508.cells5088,Page508.cells5089]

noncomputable def total508 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2107321057)),(.ofNat (nat_lit 2107353067)),true⟩,⟨(.ofNat (nat_lit 6403258648)),(.ofNat (nat_lit 6403290658)),true⟩,⟨(.ofNat (nat_lit 301630275532805)),(.ofNat (nat_lit 301630275564815)),true⟩,⟨(.ofNat (nat_lit 105543137672355)),(.ofNat (nat_lit 105543137704367)),true⟩,⟨(.ofNat (nat_lit 22802854060603)),(.ofNat (nat_lit 22802854092613)),true⟩,⟨(.ofNat (nat_lit 38390698512499)),(.ofNat (nat_lit 38390698544510)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4947502334959956)),(.ofNat (nat_lit 4947502339094125)),true⟩,⟨(.ofNat (nat_lit 1735640149836642)),(.ofNat (nat_lit 1735640151418514)),true⟩,⟨(.ofNat (nat_lit 374747583508271)),(.ofNat (nat_lit 374747583898398)),true⟩,⟨(.ofNat (nat_lit 627334233998130)),(.ofNat (nat_lit 627334234609100)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 329327813)),(.ofNat (nat_lit 329359824)),true⟩,⟨(.ofNat (nat_lit 851301839)),(.ofNat (nat_lit 851333849)),true⟩,⟨(.ofNat (nat_lit 6601758751931)),(.ofNat (nat_lit 6601758783941)),true⟩,⟨(.ofNat (nat_lit 2029044744850)),(.ofNat (nat_lit 2029044776861)),true⟩,⟨(.ofNat (nat_lit 481880343637)),(.ofNat (nat_lit 481880375649)),true⟩,⟨(.ofNat (nat_lit 647443477004)),(.ofNat (nat_lit 647443509015)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 85301341557222)),(.ofNat (nat_lit 85301341710865)),true⟩,⟨(.ofNat (nat_lit 24541344096875)),(.ofNat (nat_lit 24541344162481)),true⟩,⟨(.ofNat (nat_lit 5446157457300)),(.ofNat (nat_lit 5446157496465)),true⟩,⟨(.ofNat (nat_lit 7263554127563)),(.ofNat (nat_lit 7263554169087)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 49500170101230775575)),(.ofNat (nat_lit 49500170101230778295)),true⟩⟩

theorem page508 : Span 5080 5090 list508 total508 :=
  ⟨.link (by decide +kernel) Page508.sums5080 <|
    .link (by decide +kernel) Page508.sums5081 <|
    .link (by decide +kernel) Page508.sums5082 <|
    .link (by decide +kernel) Page508.sums5083 <|
    .link (by decide +kernel) Page508.sums5084 <|
    .link (by decide +kernel) Page508.sums5085 <|
    .link (by decide +kernel) Page508.sums5086 <|
    .link (by decide +kernel) Page508.sums5087 <|
    .link (by decide +kernel) Page508.sums5088 <|
    .link (by decide +kernel) Page508.sums5089 <| .nil 5090,
    by decide +kernel⟩

noncomputable def list512 : List Wide := [Page512.cells5120,Page512.cells5121,Page512.cells5122,Page512.cells5123,Page512.cells5124,Page512.cells5125,Page512.cells5126,Page512.cells5127,Page512.cells5128,Page512.cells5129]

noncomputable def total512 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2481323305)),(.ofNat (nat_lit 2481355315)),true⟩,⟨(.ofNat (nat_lit 7568700069)),(.ofNat (nat_lit 7568732079)),true⟩,⟨(.ofNat (nat_lit 383697488379879)),(.ofNat (nat_lit 383697488411891)),true⟩,⟨(.ofNat (nat_lit 134366303542337)),(.ofNat (nat_lit 134366303574347)),true⟩,⟨(.ofNat (nat_lit 29031358887384)),(.ofNat (nat_lit 29031358919394)),true⟩,⟨(.ofNat (nat_lit 48870075638681)),(.ofNat (nat_lit 48870075670691)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6298442044213497)),(.ofNat (nat_lit 6298442049490650)),true⟩,⟨(.ofNat (nat_lit 2209490674555789)),(.ofNat (nat_lit 2209490676567592)),true⟩,⟨(.ofNat (nat_lit 476878868670317)),(.ofNat (nat_lit 476878869159310)),true⟩,⟨(.ofNat (nat_lit 798158886541814)),(.ofNat (nat_lit 798158887312537)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 450897663)),(.ofNat (nat_lit 450929674)),true⟩,⟨(.ofNat (nat_lit 1167847229)),(.ofNat (nat_lit 1167879241)),true⟩,⟨(.ofNat (nat_lit 9855075568299)),(.ofNat (nat_lit 9855075600310)),true⟩,⟨(.ofNat (nat_lit 2999270289243)),(.ofNat (nat_lit 2999270321254)),true⟩,⟨(.ofNat (nat_lit 705043384675)),(.ofNat (nat_lit 705043416687)),true⟩,⟨(.ofNat (nat_lit 926101969453)),(.ofNat (nat_lit 926102001464)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 122811047993401)),(.ofNat (nat_lit 122811048197674)),true⟩,⟨(.ofNat (nat_lit 34965548310833)),(.ofNat (nat_lit 34965548389910)),true⟩,⟨(.ofNat (nat_lit 7657831071490)),(.ofNat (nat_lit 7657831113366)),true⟩,⟨(.ofNat (nat_lit 10035682179003)),(.ofNat (nat_lit 10035682223936)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 55535022013325290801)),(.ofNat (nat_lit 55535022013325293522)),true⟩⟩

theorem page512 : Span 5120 5130 list512 total512 :=
  ⟨.link (by decide +kernel) Page512.sums5120 <|
    .link (by decide +kernel) Page512.sums5121 <|
    .link (by decide +kernel) Page512.sums5122 <|
    .link (by decide +kernel) Page512.sums5123 <|
    .link (by decide +kernel) Page512.sums5124 <|
    .link (by decide +kernel) Page512.sums5125 <|
    .link (by decide +kernel) Page512.sums5126 <|
    .link (by decide +kernel) Page512.sums5127 <|
    .link (by decide +kernel) Page512.sums5128 <|
    .link (by decide +kernel) Page512.sums5129 <| .nil 5130,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

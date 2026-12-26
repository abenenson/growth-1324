module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part485
public import Growth1324.Lower.Data.Facts.Slope.Part489
public import Growth1324.Lower.Data.Facts.Slope.Part493
public import Growth1324.Lower.Data.Facts.Slope.Part497
public import Growth1324.Lower.Data.Facts.Slope.Part501
public import Growth1324.Lower.Data.Facts.Slope.Part505
public import Growth1324.Lower.Data.Facts.Slope.Part509
public import Growth1324.Lower.Data.Facts.Slope.Part513
public import Growth1324.Lower.Data.Facts.Slope.Part521
public import Growth1324.Lower.Data.Facts.Slope.Part525
public import Growth1324.Lower.Data.Facts.Slope.Part529
public import Growth1324.Lower.Data.Facts.Slope.Part533
public import Growth1324.Lower.Data.Facts.Slope.Part537
public import Growth1324.Lower.Data.Facts.Slope.Part541
public import Growth1324.Lower.Data.Facts.Slope.Part545
public import Growth1324.Lower.Data.Facts.Slope.Part549
public import Growth1324.Lower.Data.Facts.Slope.Part553
public import Growth1324.Lower.Data.Facts.Slope.Part557
public import Growth1324.Lower.Data.Facts.Slope.Part561
public import Growth1324.Lower.Data.Facts.Slope.Part565

/-! # Spans of 20 pages, 485 to 565

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list485 : List Wide := [Page485.cells4850,Page485.cells4851,Page485.cells4852,Page485.cells4853,Page485.cells4854,Page485.cells4855,Page485.cells4856,Page485.cells4857,Page485.cells4858,Page485.cells4859]

noncomputable def total485 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2372432787)),(.ofNat (nat_lit 2372464798)),true⟩,⟨(.ofNat (nat_lit 7075739517)),(.ofNat (nat_lit 7075771528)),true⟩,⟨(.ofNat (nat_lit 158677716220088)),(.ofNat (nat_lit 158677716252099)),true⟩,⟨(.ofNat (nat_lit 56717050142992)),(.ofNat (nat_lit 56717050175002)),true⟩,⟨(.ofNat (nat_lit 12151040691153)),(.ofNat (nat_lit 12151040723163)),true⟩,⟨(.ofNat (nat_lit 21147335364348)),(.ofNat (nat_lit 21147335396359)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2252676658304104)),(.ofNat (nat_lit 2252676660021174)),true⟩,⟨(.ofNat (nat_lit 804049590516538)),(.ofNat (nat_lit 804049591210030)),true⟩,⟨(.ofNat (nat_lit 173206435557767)),(.ofNat (nat_lit 173206435745024)),true⟩,⟨(.ofNat (nat_lit 295779821242424)),(.ofNat (nat_lit 295779821527474)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 102842591)),(.ofNat (nat_lit 102874601)),true⟩,⟨(.ofNat (nat_lit 266686186)),(.ofNat (nat_lit 266718196)),true⟩,⟨(.ofNat (nat_lit 1264405519856)),(.ofNat (nat_lit 1264405551866)),true⟩,⟨(.ofNat (nat_lit 541984839200)),(.ofNat (nat_lit 541984871210)),true⟩,⟨(.ofNat (nat_lit 104803867003)),(.ofNat (nat_lit 104803899013)),true⟩,⟨(.ofNat (nat_lit 213818858132)),(.ofNat (nat_lit 213818890142)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15551033991468)),(.ofNat (nat_lit 15551034040851)),true⟩,⟨(.ofNat (nat_lit 6353958246078)),(.ofNat (nat_lit 6353958285120)),true⟩,⟨(.ofNat (nat_lit 1175833965814)),(.ofNat (nat_lit 1175833999103)),true⟩,⟨(.ofNat (nat_lit 2373778310119)),(.ofNat (nat_lit 2373778344707)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 90323486123209533393)),(.ofNat (nat_lit 90323486123209536114)),true⟩⟩

theorem page485 : Span 4850 4860 list485 total485 :=
  ⟨.link (by decide +kernel) Page485.sums4850 <|
    .link (by decide +kernel) Page485.sums4851 <|
    .link (by decide +kernel) Page485.sums4852 <|
    .link (by decide +kernel) Page485.sums4853 <|
    .link (by decide +kernel) Page485.sums4854 <|
    .link (by decide +kernel) Page485.sums4855 <|
    .link (by decide +kernel) Page485.sums4856 <|
    .link (by decide +kernel) Page485.sums4857 <|
    .link (by decide +kernel) Page485.sums4858 <|
    .link (by decide +kernel) Page485.sums4859 <| .nil 4860,
    by decide +kernel⟩

noncomputable def list489 : List Wide := [Page489.cells4890,Page489.cells4891,Page489.cells4892,Page489.cells4893,Page489.cells4894,Page489.cells4895,Page489.cells4896,Page489.cells4897,Page489.cells4898,Page489.cells4899]

noncomputable def total489 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2422966952)),(.ofNat (nat_lit 2422998962)),true⟩,⟨(.ofNat (nat_lit 7231419282)),(.ofNat (nat_lit 7231451293)),true⟩,⟨(.ofNat (nat_lit 167801622851736)),(.ofNat (nat_lit 167801622883748)),true⟩,⟨(.ofNat (nat_lit 59878591315684)),(.ofNat (nat_lit 59878591347695)),true⟩,⟨(.ofNat (nat_lit 12829267498501)),(.ofNat (nat_lit 12829267530511)),true⟩,⟨(.ofNat (nat_lit 22223549751571)),(.ofNat (nat_lit 22223549783582)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2369948151656512)),(.ofNat (nat_lit 2369948153468948)),true⟩,⟨(.ofNat (nat_lit 844587039474524)),(.ofNat (nat_lit 844587040203881)),true⟩,⟨(.ofNat (nat_lit 181890580871350)),(.ofNat (nat_lit 181890581066930)),true⟩,⟨(.ofNat (nat_lit 309652229051397)),(.ofNat (nat_lit 309652229349243)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 129232362)),(.ofNat (nat_lit 129264372)),true⟩,⟨(.ofNat (nat_lit 335207309)),(.ofNat (nat_lit 335239319)),true⟩,⟨(.ofNat (nat_lit 1641858398851)),(.ofNat (nat_lit 1641858430861)),true⟩,⟨(.ofNat (nat_lit 666288429736)),(.ofNat (nat_lit 666288461746)),true⟩,⟨(.ofNat (nat_lit 129324674019)),(.ofNat (nat_lit 129324706029)),true⟩,⟨(.ofNat (nat_lit 245472781368)),(.ofNat (nat_lit 245472813379)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 19678239668419)),(.ofNat (nat_lit 19678239722334)),true⟩,⟨(.ofNat (nat_lit 7605384582700)),(.ofNat (nat_lit 7605384623057)),true⟩,⟨(.ofNat (nat_lit 1397817846422)),(.ofNat (nat_lit 1397817879925)),true⟩,⟨(.ofNat (nat_lit 2640947358144)),(.ofNat (nat_lit 2640947392976)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 89700882324958485392)),(.ofNat (nat_lit 89700882324958488112)),true⟩⟩

theorem page489 : Span 4890 4900 list489 total489 :=
  ⟨.link (by decide +kernel) Page489.sums4890 <|
    .link (by decide +kernel) Page489.sums4891 <|
    .link (by decide +kernel) Page489.sums4892 <|
    .link (by decide +kernel) Page489.sums4893 <|
    .link (by decide +kernel) Page489.sums4894 <|
    .link (by decide +kernel) Page489.sums4895 <|
    .link (by decide +kernel) Page489.sums4896 <|
    .link (by decide +kernel) Page489.sums4897 <|
    .link (by decide +kernel) Page489.sums4898 <|
    .link (by decide +kernel) Page489.sums4899 <| .nil 4900,
    by decide +kernel⟩

noncomputable def list493 : List Wide := [Page493.cells4930,Page493.cells4931,Page493.cells4932,Page493.cells4933,Page493.cells4934,Page493.cells4935,Page493.cells4936,Page493.cells4937,Page493.cells4938,Page493.cells4939]

noncomputable def total493 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2353397389)),(.ofNat (nat_lit 2353429399)),true⟩,⟨(.ofNat (nat_lit 7053434027)),(.ofNat (nat_lit 7053466037)),true⟩,⟨(.ofNat (nat_lit 201250697286386)),(.ofNat (nat_lit 201250697318397)),true⟩,⟨(.ofNat (nat_lit 71611878411924)),(.ofNat (nat_lit 71611878443935)),true⟩,⟨(.ofNat (nat_lit 15330031498517)),(.ofNat (nat_lit 15330031530527)),true⟩,⟨(.ofNat (nat_lit 26434030659422)),(.ofNat (nat_lit 26434030691432)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2982508630570656)),(.ofNat (nat_lit 2982508632922486)),true⟩,⟨(.ofNat (nat_lit 1059309788696414)),(.ofNat (nat_lit 1059309789627124)),true⟩,⟨(.ofNat (nat_lit 227796464799980)),(.ofNat (nat_lit 227796465041215)),true⟩,⟨(.ofNat (nat_lit 386636541402636)),(.ofNat (nat_lit 386636541774810)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 177059024)),(.ofNat (nat_lit 177091034)),true⟩,⟨(.ofNat (nat_lit 459208994)),(.ofNat (nat_lit 459241005)),true⟩,⟨(.ofNat (nat_lit 2800530704165)),(.ofNat (nat_lit 2800530736175)),true⟩,⟨(.ofNat (nat_lit 1109306289696)),(.ofNat (nat_lit 1109306321707)),true⟩,⟨(.ofNat (nat_lit 213146774416)),(.ofNat (nat_lit 213146806428)),true⟩,⟨(.ofNat (nat_lit 390319859256)),(.ofNat (nat_lit 390319891267)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 34517283897737)),(.ofNat (nat_lit 34517283969509)),true⟩,⟨(.ofNat (nat_lit 13044515021545)),(.ofNat (nat_lit 13044515068384)),true⟩,⟨(.ofNat (nat_lit 2361612270563)),(.ofNat (nat_lit 2361612305177)),true⟩,⟨(.ofNat (nat_lit 4335182714849)),(.ofNat (nat_lit 4335182751658)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 75796492371994613934)),(.ofNat (nat_lit 75796492371994616655)),true⟩⟩

theorem page493 : Span 4930 4940 list493 total493 :=
  ⟨.link (by decide +kernel) Page493.sums4930 <|
    .link (by decide +kernel) Page493.sums4931 <|
    .link (by decide +kernel) Page493.sums4932 <|
    .link (by decide +kernel) Page493.sums4933 <|
    .link (by decide +kernel) Page493.sums4934 <|
    .link (by decide +kernel) Page493.sums4935 <|
    .link (by decide +kernel) Page493.sums4936 <|
    .link (by decide +kernel) Page493.sums4937 <|
    .link (by decide +kernel) Page493.sums4938 <|
    .link (by decide +kernel) Page493.sums4939 <| .nil 4940,
    by decide +kernel⟩

noncomputable def list497 : List Wide := [Page497.cells4970,Page497.cells4971,Page497.cells4972,Page497.cells4973,Page497.cells4974,Page497.cells4975,Page497.cells4976,Page497.cells4977,Page497.cells4978,Page497.cells4979]

noncomputable def total497 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2136370263)),(.ofNat (nat_lit 2136402273)),true⟩,⟨(.ofNat (nat_lit 6421206794)),(.ofNat (nat_lit 6421238804)),true⟩,⟨(.ofNat (nat_lit 212267219614140)),(.ofNat (nat_lit 212267219646150)),true⟩,⟨(.ofNat (nat_lit 74655296827750)),(.ofNat (nat_lit 74655296859760)),true⟩,⟨(.ofNat (nat_lit 16247892209658)),(.ofNat (nat_lit 16247892241668)),true⟩,⟨(.ofNat (nat_lit 27432450375432)),(.ofNat (nat_lit 27432450407444)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3140559093145253)),(.ofNat (nat_lit 3140559095583500)),true⟩,⟨(.ofNat (nat_lit 1108675235109933)),(.ofNat (nat_lit 1108675236072488)),true⟩,⟨(.ofNat (nat_lit 241108378759350)),(.ofNat (nat_lit 241108379010501)),true⟩,⟨(.ofNat (nat_lit 404212994173279)),(.ofNat (nat_lit 404212994558538)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 393318877)),(.ofNat (nat_lit 393350887)),true⟩,⟨(.ofNat (nat_lit 1018067158)),(.ofNat (nat_lit 1018099168)),true⟩,⟨(.ofNat (nat_lit 4730288452959)),(.ofNat (nat_lit 4730288484969)),true⟩,⟨(.ofNat (nat_lit 1691171382675)),(.ofNat (nat_lit 1691171414685)),true⟩,⟨(.ofNat (nat_lit 416450169576)),(.ofNat (nat_lit 416450201587)),true⟩,⟨(.ofNat (nat_lit 648067522335)),(.ofNat (nat_lit 648067554346)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 55474869270970)),(.ofNat (nat_lit 55474869373099)),true⟩,⟨(.ofNat (nat_lit 18712053799341)),(.ofNat (nat_lit 18712053854308)),true⟩,⟨(.ofNat (nat_lit 4421722507740)),(.ofNat (nat_lit 4421722545076)),true⟩,⟨(.ofNat (nat_lit 6756585903129)),(.ofNat (nat_lit 6756585943260)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 60273848791414942485)),(.ofNat (nat_lit 60273848791414945206)),true⟩⟩

theorem page497 : Span 4970 4980 list497 total497 :=
  ⟨.link (by decide +kernel) Page497.sums4970 <|
    .link (by decide +kernel) Page497.sums4971 <|
    .link (by decide +kernel) Page497.sums4972 <|
    .link (by decide +kernel) Page497.sums4973 <|
    .link (by decide +kernel) Page497.sums4974 <|
    .link (by decide +kernel) Page497.sums4975 <|
    .link (by decide +kernel) Page497.sums4976 <|
    .link (by decide +kernel) Page497.sums4977 <|
    .link (by decide +kernel) Page497.sums4978 <|
    .link (by decide +kernel) Page497.sums4979 <| .nil 4980,
    by decide +kernel⟩

noncomputable def list501 : List Wide := [Page501.cells5010,Page501.cells5011,Page501.cells5012,Page501.cells5013,Page501.cells5014,Page501.cells5015,Page501.cells5016,Page501.cells5017,Page501.cells5018,Page501.cells5019]

noncomputable def total501 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2158795328)),(.ofNat (nat_lit 2158827338)),true⟩,⟨(.ofNat (nat_lit 6530247321)),(.ofNat (nat_lit 6530279331)),true⟩,⟨(.ofNat (nat_lit 240381146170418)),(.ofNat (nat_lit 240381146202430)),true⟩,⟨(.ofNat (nat_lit 84336202532692)),(.ofNat (nat_lit 84336202564702)),true⟩,⟨(.ofNat (nat_lit 18272632513227)),(.ofNat (nat_lit 18272632545239)),true⟩,⟨(.ofNat (nat_lit 30885725484227)),(.ofNat (nat_lit 30885725516237)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3685898474716516)),(.ofNat (nat_lit 3685898477653755)),true⟩,⟨(.ofNat (nat_lit 1297682482244917)),(.ofNat (nat_lit 1297682483389935)),true⟩,⟨(.ofNat (nat_lit 281135407191268)),(.ofNat (nat_lit 281135407483341)),true⟩,⟨(.ofNat (nat_lit 471658618770479)),(.ofNat (nat_lit 471658619222409)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 371441756)),(.ofNat (nat_lit 371473767)),true⟩,⟨(.ofNat (nat_lit 961207672)),(.ofNat (nat_lit 961239684)),true⟩,⟨(.ofNat (nat_lit 5026346641587)),(.ofNat (nat_lit 5026346673597)),true⟩,⟨(.ofNat (nat_lit 1646327077031)),(.ofNat (nat_lit 1646327109041)),true⟩,⟨(.ofNat (nat_lit 398024569134)),(.ofNat (nat_lit 398024601144)),true⟩,⟨(.ofNat (nat_lit 589877113423)),(.ofNat (nat_lit 589877145433)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 60466671243102)),(.ofNat (nat_lit 60466671354913)),true⟩,⟨(.ofNat (nat_lit 18554568555593)),(.ofNat (nat_lit 18554568611064)),true⟩,⟨(.ofNat (nat_lit 4248775595056)),(.ofNat (nat_lit 4248775632269)),true⟩,⟨(.ofNat (nat_lit 6186138068381)),(.ofNat (nat_lit 6186138107916)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 58432413153106538379)),(.ofNat (nat_lit 58432413153106541101)),true⟩⟩

theorem page501 : Span 5010 5020 list501 total501 :=
  ⟨.link (by decide +kernel) Page501.sums5010 <|
    .link (by decide +kernel) Page501.sums5011 <|
    .link (by decide +kernel) Page501.sums5012 <|
    .link (by decide +kernel) Page501.sums5013 <|
    .link (by decide +kernel) Page501.sums5014 <|
    .link (by decide +kernel) Page501.sums5015 <|
    .link (by decide +kernel) Page501.sums5016 <|
    .link (by decide +kernel) Page501.sums5017 <|
    .link (by decide +kernel) Page501.sums5018 <|
    .link (by decide +kernel) Page501.sums5019 <| .nil 5020,
    by decide +kernel⟩

noncomputable def list505 : List Wide := [Page505.cells5050,Page505.cells5051,Page505.cells5052,Page505.cells5053,Page505.cells5054,Page505.cells5055,Page505.cells5056,Page505.cells5057,Page505.cells5058,Page505.cells5059]

noncomputable def total505 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1962891371)),(.ofNat (nat_lit 1962923381)),true⟩,⟨(.ofNat (nat_lit 5935735641)),(.ofNat (nat_lit 5935767651)),true⟩,⟨(.ofNat (nat_lit 221491967924632)),(.ofNat (nat_lit 221491967956644)),true⟩,⟨(.ofNat (nat_lit 77637722296343)),(.ofNat (nat_lit 77637722328353)),true⟩,⟨(.ofNat (nat_lit 16810188338341)),(.ofNat (nat_lit 16810188370351)),true⟩,⟨(.ofNat (nat_lit 28341532833210)),(.ofNat (nat_lit 28341532865220)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3369617804042123)),(.ofNat (nat_lit 3369617806730031)),true⟩,⟨(.ofNat (nat_lit 1185649339449500)),(.ofNat (nat_lit 1185649340498525)),true⟩,⟨(.ofNat (nat_lit 256718282375343)),(.ofNat (nat_lit 256718282644921)),true⟩,⟨(.ofNat (nat_lit 430126774692254)),(.ofNat (nat_lit 430126775107292)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 323063012)),(.ofNat (nat_lit 323095022)),true⟩,⟨(.ofNat (nat_lit 835253839)),(.ofNat (nat_lit 835285849)),true⟩,⟨(.ofNat (nat_lit 4451654302203)),(.ofNat (nat_lit 4451654334213)),true⟩,⟨(.ofNat (nat_lit 1392119571862)),(.ofNat (nat_lit 1392119603874)),true⟩,⟨(.ofNat (nat_lit 336287817656)),(.ofNat (nat_lit 336287849666)),true⟩,⟨(.ofNat (nat_lit 465697184597)),(.ofNat (nat_lit 465697216607)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 52530721096446)),(.ofNat (nat_lit 52530721197406)),true⟩,⟨(.ofNat (nat_lit 15399185894133)),(.ofNat (nat_lit 15399185945463)),true⟩,⟨(.ofNat (nat_lit 3492629215410)),(.ofNat (nat_lit 3492629251622)),true⟩,⟨(.ofNat (nat_lit 4774009435045)),(.ofNat (nat_lit 4774009472771)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 52598485209907618243)),(.ofNat (nat_lit 52598485209907620964)),true⟩⟩

theorem page505 : Span 5050 5060 list505 total505 :=
  ⟨.link (by decide +kernel) Page505.sums5050 <|
    .link (by decide +kernel) Page505.sums5051 <|
    .link (by decide +kernel) Page505.sums5052 <|
    .link (by decide +kernel) Page505.sums5053 <|
    .link (by decide +kernel) Page505.sums5054 <|
    .link (by decide +kernel) Page505.sums5055 <|
    .link (by decide +kernel) Page505.sums5056 <|
    .link (by decide +kernel) Page505.sums5057 <|
    .link (by decide +kernel) Page505.sums5058 <|
    .link (by decide +kernel) Page505.sums5059 <| .nil 5060,
    by decide +kernel⟩

noncomputable def list509 : List Wide := [Page509.cells5090,Page509.cells5091,Page509.cells5092,Page509.cells5093,Page509.cells5094,Page509.cells5095,Page509.cells5096,Page509.cells5097,Page509.cells5098,Page509.cells5099]

noncomputable def total509 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2239664650)),(.ofNat (nat_lit 2239696661)),true⟩,⟨(.ofNat (nat_lit 6784995766)),(.ofNat (nat_lit 6785027777)),true⟩,⟨(.ofNat (nat_lit 272109176931513)),(.ofNat (nat_lit 272109176963524)),true⟩,⟨(.ofNat (nat_lit 95411980499134)),(.ofNat (nat_lit 95411980531144)),true⟩,⟨(.ofNat (nat_lit 20647916762494)),(.ofNat (nat_lit 20647916794504)),true⟩,⟨(.ofNat (nat_lit 34782468786945)),(.ofNat (nat_lit 34782468818955)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4168690855045829)),(.ofNat (nat_lit 4168690858393310)),true⟩,⟨(.ofNat (nat_lit 1466186024274294)),(.ofNat (nat_lit 1466186025572831)),true⟩,⟨(.ofNat (nat_lit 317194410327501)),(.ofNat (nat_lit 317194410654699)),true⟩,⟨(.ofNat (nat_lit 531173542828528)),(.ofNat (nat_lit 531173543336404)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 328429453)),(.ofNat (nat_lit 328461464)),true⟩,⟨(.ofNat (nat_lit 849696147)),(.ofNat (nat_lit 849728157)),true⟩,⟨(.ofNat (nat_lit 5575966284659)),(.ofNat (nat_lit 5575966316669)),true⟩,⟨(.ofNat (nat_lit 1708990315481)),(.ofNat (nat_lit 1708990347493)),true⟩,⟨(.ofNat (nat_lit 406760860824)),(.ofNat (nat_lit 406760892834)),true⟩,⟨(.ofNat (nat_lit 541514037640)),(.ofNat (nat_lit 541514069652)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 66297952660027)),(.ofNat (nat_lit 66297952780692)),true⟩,⟨(.ofNat (nat_lit 19038573995348)),(.ofNat (nat_lit 19038574051719)),true⟩,⟨(.ofNat (nat_lit 4232190656288)),(.ofNat (nat_lit 4232190693474)),true⟩,⟨(.ofNat (nat_lit 5598633826703)),(.ofNat (nat_lit 5598633865540)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 54689553779848424600)),(.ofNat (nat_lit 54689553779848427322)),true⟩⟩

theorem page509 : Span 5090 5100 list509 total509 :=
  ⟨.link (by decide +kernel) Page509.sums5090 <|
    .link (by decide +kernel) Page509.sums5091 <|
    .link (by decide +kernel) Page509.sums5092 <|
    .link (by decide +kernel) Page509.sums5093 <|
    .link (by decide +kernel) Page509.sums5094 <|
    .link (by decide +kernel) Page509.sums5095 <|
    .link (by decide +kernel) Page509.sums5096 <|
    .link (by decide +kernel) Page509.sums5097 <|
    .link (by decide +kernel) Page509.sums5098 <|
    .link (by decide +kernel) Page509.sums5099 <| .nil 5100,
    by decide +kernel⟩

noncomputable def list513 : List Wide := [Page513.cells5130,Page513.cells5131,Page513.cells5132,Page513.cells5133,Page513.cells5134,Page513.cells5135,Page513.cells5136,Page513.cells5137,Page513.cells5138,Page513.cells5139]

noncomputable def total513 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3630162706)),(.ofNat (nat_lit 3630194717)),true⟩,⟨(.ofNat (nat_lit 11144901205)),(.ofNat (nat_lit 11144933215)),true⟩,⟨(.ofNat (nat_lit 702331046166803)),(.ofNat (nat_lit 702331046198813)),true⟩,⟨(.ofNat (nat_lit 245643267812681)),(.ofNat (nat_lit 245643267844692)),true⟩,⟨(.ofNat (nat_lit 53021128552404)),(.ofNat (nat_lit 53021128584414)),true⟩,⟨(.ofNat (nat_lit 89199554963989)),(.ofNat (nat_lit 89199554995999)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12108485387157365)),(.ofNat (nat_lit 12108485397560067)),true⟩,⟨(.ofNat (nat_lit 4240040835683410)),(.ofNat (nat_lit 4240040839601569)),true⟩,⟨(.ofNat (nat_lit 913835802425207)),(.ofNat (nat_lit 913835803349015)),true⟩,⟨(.ofNat (nat_lit 1528914405050425)),(.ofNat (nat_lit 1528914406526530)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 687511907)),(.ofNat (nat_lit 687543918)),true⟩,⟨(.ofNat (nat_lit 1782750830)),(.ofNat (nat_lit 1782782842)),true⟩,⟨(.ofNat (nat_lit 18271458817670)),(.ofNat (nat_lit 18271458849681)),true⟩,⟨(.ofNat (nat_lit 5552843019044)),(.ofNat (nat_lit 5552843051054)),true⟩,⟨(.ofNat (nat_lit 1300717910961)),(.ofNat (nat_lit 1300717942972)),true⟩,⟨(.ofNat (nat_lit 1702907815024)),(.ofNat (nat_lit 1702907847035)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 233670905707757)),(.ofNat (nat_lit 233670906074525)),true⟩,⟨(.ofNat (nat_lit 66381972855627)),(.ofNat (nat_lit 66381972979014)),true⟩,⟨(.ofNat (nat_lit 14477258335241)),(.ofNat (nat_lit 14477258386354)),true⟩,⟨(.ofNat (nat_lit 18935662673297)),(.ofNat (nat_lit 18935662730285)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 63340339540503083477)),(.ofNat (nat_lit 63340339540503086198)),true⟩⟩

theorem page513 : Span 5130 5140 list513 total513 :=
  ⟨.link (by decide +kernel) Page513.sums5130 <|
    .link (by decide +kernel) Page513.sums5131 <|
    .link (by decide +kernel) Page513.sums5132 <|
    .link (by decide +kernel) Page513.sums5133 <|
    .link (by decide +kernel) Page513.sums5134 <|
    .link (by decide +kernel) Page513.sums5135 <|
    .link (by decide +kernel) Page513.sums5136 <|
    .link (by decide +kernel) Page513.sums5137 <|
    .link (by decide +kernel) Page513.sums5138 <|
    .link (by decide +kernel) Page513.sums5139 <| .nil 5140,
    by decide +kernel⟩

noncomputable def list521 : List Wide := [Page521.cells5201,Page521.cells5202,Page521.cells5203,Page521.cells5204,Page521.cells5205,Page521.cells5206,Page521.cells5207,Page521.cells5208,Page521.cells5209,Page521.cells5210]

noncomputable def total521 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 249087896)),(.ofNat (nat_lit 249103906)),true⟩,⟨(.ofNat (nat_lit 793750271)),(.ofNat (nat_lit 793766282)),true⟩,⟨(.ofNat (nat_lit 36286199037375)),(.ofNat (nat_lit 36286199053385)),true⟩,⟨(.ofNat (nat_lit 12980459578738)),(.ofNat (nat_lit 12980459594749)),true⟩,⟨(.ofNat (nat_lit 2776663683643)),(.ofNat (nat_lit 2776663699653)),true⟩,⟨(.ofNat (nat_lit 4852775611388)),(.ofNat (nat_lit 4852775627399)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 568170126688766)),(.ofNat (nat_lit 568170127140673)),true⟩,⟨(.ofNat (nat_lit 202663224852044)),(.ofNat (nat_lit 202663225037114)),true⟩,⟨(.ofNat (nat_lit 43590395364640)),(.ofNat (nat_lit 43590395419983)),true⟩,⟨(.ofNat (nat_lit 74647744364997)),(.ofNat (nat_lit 74647744445463)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 262703)),(.ofNat (nat_lit 278713)),true⟩,⟨(.ofNat (nat_lit 771725)),(.ofNat (nat_lit 787735)),true⟩,⟨(.ofNat (nat_lit 14711960397)),(.ofNat (nat_lit 14711976407)),true⟩,⟨(.ofNat (nat_lit 7213860428)),(.ofNat (nat_lit 7213876438)),true⟩,⟨(.ofNat (nat_lit 1378394714)),(.ofNat (nat_lit 1378410724)),true⟩,⟨(.ofNat (nat_lit 3143302862)),(.ofNat (nat_lit 3143318872)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 206031965264)),(.ofNat (nat_lit 206031981421)),true⟩,⟨(.ofNat (nat_lit 97727152592)),(.ofNat (nat_lit 97727168673)),true⟩,⟨(.ofNat (nat_lit 18354653103)),(.ofNat (nat_lit 18354669128)),true⟩,⟨(.ofNat (nat_lit 41222273725)),(.ofNat (nat_lit 41222289765)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 43025682885461173954)),(.ofNat (nat_lit 43025682885461175320)),true⟩⟩

theorem page521 : Span 5201 5211 list521 total521 :=
  ⟨.link (by decide +kernel) Page521.sums5201 <|
    .link (by decide +kernel) Page521.sums5202 <|
    .link (by decide +kernel) Page521.sums5203 <|
    .link (by decide +kernel) Page521.sums5204 <|
    .link (by decide +kernel) Page521.sums5205 <|
    .link (by decide +kernel) Page521.sums5206 <|
    .link (by decide +kernel) Page521.sums5207 <|
    .link (by decide +kernel) Page521.sums5208 <|
    .link (by decide +kernel) Page521.sums5209 <|
    .link (by decide +kernel) Page521.sums5210 <| .nil 5211,
    by decide +kernel⟩

noncomputable def list525 : List Wide := [Page525.cells5241,Page525.cells5242,Page525.cells5243,Page525.cells5244,Page525.cells5245,Page525.cells5246,Page525.cells5247,Page525.cells5248,Page525.cells5249,Page525.cells5250]

noncomputable def total525 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 374953951)),(.ofNat (nat_lit 374969961)),true⟩,⟨(.ofNat (nat_lit 1179798284)),(.ofNat (nat_lit 1179814294)),true⟩,⟨(.ofNat (nat_lit 39305997734097)),(.ofNat (nat_lit 39305997750107)),true⟩,⟨(.ofNat (nat_lit 14115306019806)),(.ofNat (nat_lit 14115306035818)),true⟩,⟨(.ofNat (nat_lit 3034906801347)),(.ofNat (nat_lit 3034906817360)),true⟩,⟨(.ofNat (nat_lit 5299548182681)),(.ofNat (nat_lit 5299548198691)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 567601876600734)),(.ofNat (nat_lit 567601877028702)),true⟩,⟨(.ofNat (nat_lit 203444759174167)),(.ofNat (nat_lit 203444759352636)),true⟩,⟨(.ofNat (nat_lit 43956285668507)),(.ofNat (nat_lit 43956285722831)),true⟩,⟨(.ofNat (nat_lit 75279814013824)),(.ofNat (nat_lit 75279814092362)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1073650)),(.ofNat (nat_lit 1089660)),true⟩,⟨(.ofNat (nat_lit 3013157)),(.ofNat (nat_lit 3029167)),true⟩,⟨(.ofNat (nat_lit 23580900649)),(.ofNat (nat_lit 23580916659)),true⟩,⟨(.ofNat (nat_lit 11693732141)),(.ofNat (nat_lit 11693748151)),true⟩,⟨(.ofNat (nat_lit 2380172564)),(.ofNat (nat_lit 2380188574)),true⟩,⟨(.ofNat (nat_lit 5199760413)),(.ofNat (nat_lit 5199776423)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 299444672917)),(.ofNat (nat_lit 299444689128)),true⟩,⟨(.ofNat (nat_lit 143367472936)),(.ofNat (nat_lit 143367489042)),true⟩,⟨(.ofNat (nat_lit 28563917949)),(.ofNat (nat_lit 28563933978)),true⟩,⟨(.ofNat (nat_lit 61508328753)),(.ofNat (nat_lit 61508344806)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 67326895756023883655)),(.ofNat (nat_lit 67326895756023885019)),true⟩⟩

theorem page525 : Span 5241 5251 list525 total525 :=
  ⟨.link (by decide +kernel) Page525.sums5241 <|
    .link (by decide +kernel) Page525.sums5242 <|
    .link (by decide +kernel) Page525.sums5243 <|
    .link (by decide +kernel) Page525.sums5244 <|
    .link (by decide +kernel) Page525.sums5245 <|
    .link (by decide +kernel) Page525.sums5246 <|
    .link (by decide +kernel) Page525.sums5247 <|
    .link (by decide +kernel) Page525.sums5248 <|
    .link (by decide +kernel) Page525.sums5249 <|
    .link (by decide +kernel) Page525.sums5250 <| .nil 5251,
    by decide +kernel⟩

noncomputable def list529 : List Wide := [Page529.cells5281,Page529.cells5282,Page529.cells5283,Page529.cells5284,Page529.cells5285,Page529.cells5286,Page529.cells5287,Page529.cells5288,Page529.cells5289,Page529.cells5290]

noncomputable def total529 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 227446446)),(.ofNat (nat_lit 227462456)),true⟩,⟨(.ofNat (nat_lit 726829992)),(.ofNat (nat_lit 726846002)),true⟩,⟨(.ofNat (nat_lit 35738688643886)),(.ofNat (nat_lit 35738688659896)),true⟩,⟨(.ofNat (nat_lit 12766869188767)),(.ofNat (nat_lit 12766869204777)),true⟩,⟨(.ofNat (nat_lit 2708562464357)),(.ofNat (nat_lit 2708562480367)),true⟩,⟨(.ofNat (nat_lit 4753631020978)),(.ofNat (nat_lit 4753631036988)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 568471727672829)),(.ofNat (nat_lit 568471728132724)),true⟩,⟨(.ofNat (nat_lit 202467090751296)),(.ofNat (nat_lit 202467090938834)),true⟩,⟨(.ofNat (nat_lit 43293104413046)),(.ofNat (nat_lit 43293104468690)),true⟩,⟨(.ofNat (nat_lit 74341336712431)),(.ofNat (nat_lit 74341336793588)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1790157)),(.ofNat (nat_lit 1806167)),true⟩,⟨(.ofNat (nat_lit 5007571)),(.ofNat (nat_lit 5023581)),true⟩,⟨(.ofNat (nat_lit 79011930784)),(.ofNat (nat_lit 79011946794)),true⟩,⟨(.ofNat (nat_lit 37526740872)),(.ofNat (nat_lit 37526756883)),true⟩,⟨(.ofNat (nat_lit 6314960589)),(.ofNat (nat_lit 6314976599)),true⟩,⟨(.ofNat (nat_lit 15455216133)),(.ofNat (nat_lit 15455232143)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1164240684265)),(.ofNat (nat_lit 1164240701445)),true⟩,⟨(.ofNat (nat_lit 533164388913)),(.ofNat (nat_lit 533164405459)),true⟩,⟨(.ofNat (nat_lit 86649077306)),(.ofNat (nat_lit 86649093403)),true⟩,⟨(.ofNat (nat_lit 210966561443)),(.ofNat (nat_lit 210966577662)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 40574489845542538810)),(.ofNat (nat_lit 40574489845542540175)),true⟩⟩

theorem page529 : Span 5281 5291 list529 total529 :=
  ⟨.link (by decide +kernel) Page529.sums5281 <|
    .link (by decide +kernel) Page529.sums5282 <|
    .link (by decide +kernel) Page529.sums5283 <|
    .link (by decide +kernel) Page529.sums5284 <|
    .link (by decide +kernel) Page529.sums5285 <|
    .link (by decide +kernel) Page529.sums5286 <|
    .link (by decide +kernel) Page529.sums5287 <|
    .link (by decide +kernel) Page529.sums5288 <|
    .link (by decide +kernel) Page529.sums5289 <|
    .link (by decide +kernel) Page529.sums5290 <| .nil 5291,
    by decide +kernel⟩

noncomputable def list533 : List Wide := [Page533.cells5321,Page533.cells5322,Page533.cells5323,Page533.cells5324,Page533.cells5325,Page533.cells5326,Page533.cells5327,Page533.cells5328,Page533.cells5329,Page533.cells5330]

noncomputable def total533 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 242560277)),(.ofNat (nat_lit 242576287)),true⟩,⟨(.ofNat (nat_lit 761821267)),(.ofNat (nat_lit 761837277)),true⟩,⟨(.ofNat (nat_lit 30398997819267)),(.ofNat (nat_lit 30398997835277)),true⟩,⟨(.ofNat (nat_lit 10787563559471)),(.ofNat (nat_lit 10787563575481)),true⟩,⟨(.ofNat (nat_lit 2330214576408)),(.ofNat (nat_lit 2330214592419)),true⟩,⟨(.ofNat (nat_lit 4013013847471)),(.ofNat (nat_lit 4013013863481)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 487778028279427)),(.ofNat (nat_lit 487778028681748)),true⟩,⟨(.ofNat (nat_lit 172994657046259)),(.ofNat (nat_lit 172994657210708)),true⟩,⟨(.ofNat (nat_lit 37394089636818)),(.ofNat (nat_lit 37394089687293)),true⟩,⟨(.ofNat (nat_lit 63469263468217)),(.ofNat (nat_lit 63469263540526)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4490674)),(.ofNat (nat_lit 4506684)),true⟩,⟨(.ofNat (nat_lit 12441064)),(.ofNat (nat_lit 12457074)),true⟩,⟨(.ofNat (nat_lit 227697504042)),(.ofNat (nat_lit 227697520052)),true⟩,⟨(.ofNat (nat_lit 104321088385)),(.ofNat (nat_lit 104321104395)),true⟩,⟨(.ofNat (nat_lit 17986351321)),(.ofNat (nat_lit 17986367332)),true⟩,⟨(.ofNat (nat_lit 41035250432)),(.ofNat (nat_lit 41035266442)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 3570244483080)),(.ofNat (nat_lit 3570244502871)),true⟩,⟨(.ofNat (nat_lit 1578806505680)),(.ofNat (nat_lit 1578806523366)),true⟩,⟨(.ofNat (nat_lit 260203364967)),(.ofNat (nat_lit 260203381247)),true⟩,⟨(.ofNat (nat_lit 595354984192)),(.ofNat (nat_lit 595355000826)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 60960276317954439959)),(.ofNat (nat_lit 60960276317954441324)),true⟩⟩

theorem page533 : Span 5321 5331 list533 total533 :=
  ⟨.link (by decide +kernel) Page533.sums5321 <|
    .link (by decide +kernel) Page533.sums5322 <|
    .link (by decide +kernel) Page533.sums5323 <|
    .link (by decide +kernel) Page533.sums5324 <|
    .link (by decide +kernel) Page533.sums5325 <|
    .link (by decide +kernel) Page533.sums5326 <|
    .link (by decide +kernel) Page533.sums5327 <|
    .link (by decide +kernel) Page533.sums5328 <|
    .link (by decide +kernel) Page533.sums5329 <|
    .link (by decide +kernel) Page533.sums5330 <| .nil 5331,
    by decide +kernel⟩

noncomputable def list537 : List Wide := [Page537.cells5361,Page537.cells5362,Page537.cells5363,Page537.cells5364,Page537.cells5365,Page537.cells5366,Page537.cells5367,Page537.cells5368,Page537.cells5369,Page537.cells5370]

noncomputable def total537 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 360885251)),(.ofNat (nat_lit 360901262)),true⟩,⟨(.ofNat (nat_lit 1115460278)),(.ofNat (nat_lit 1115476289)),true⟩,⟨(.ofNat (nat_lit 29159578585639)),(.ofNat (nat_lit 29159578601650)),true⟩,⟨(.ofNat (nat_lit 10341026790314)),(.ofNat (nat_lit 10341026806325)),true⟩,⟨(.ofNat (nat_lit 2277913210151)),(.ofNat (nat_lit 2277913226163)),true⟩,⟨(.ofNat (nat_lit 3846113046805)),(.ofNat (nat_lit 3846113062816)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 374393511273367)),(.ofNat (nat_lit 374393511541027)),true⟩,⟨(.ofNat (nat_lit 133607378627469)),(.ofNat (nat_lit 133607378744630)),true⟩,⟨(.ofNat (nat_lit 29430499496683)),(.ofNat (nat_lit 29430499537215)),true⟩,⟨(.ofNat (nat_lit 49338565891786)),(.ofNat (nat_lit 49338565947100)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 154483)),(.ofNat (nat_lit 170493)),true⟩,⟨(.ofNat (nat_lit 445289)),(.ofNat (nat_lit 461299)),true⟩,⟨(.ofNat (nat_lit 3569525009)),(.ofNat (nat_lit 3569541019)),true⟩,⟨(.ofNat (nat_lit 1650704971)),(.ofNat (nat_lit 1650720981)),true⟩,⟨(.ofNat (nat_lit 393910707)),(.ofNat (nat_lit 393926717)),true⟩,⟨(.ofNat (nat_lit 751625142)),(.ofNat (nat_lit 751641152)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 46322691125)),(.ofNat (nat_lit 46322707167)),true⟩,⟨(.ofNat (nat_lit 20671099982)),(.ofNat (nat_lit 20671116007)),true⟩,⟨(.ofNat (nat_lit 4855825942)),(.ofNat (nat_lit 4855841956)),true⟩,⟨(.ofNat (nat_lit 9075523200)),(.ofNat (nat_lit 9075539217)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 81146527980480128920)),(.ofNat (nat_lit 81146527980480130285)),true⟩⟩

theorem page537 : Span 5361 5371 list537 total537 :=
  ⟨.link (by decide +kernel) Page537.sums5361 <|
    .link (by decide +kernel) Page537.sums5362 <|
    .link (by decide +kernel) Page537.sums5363 <|
    .link (by decide +kernel) Page537.sums5364 <|
    .link (by decide +kernel) Page537.sums5365 <|
    .link (by decide +kernel) Page537.sums5366 <|
    .link (by decide +kernel) Page537.sums5367 <|
    .link (by decide +kernel) Page537.sums5368 <|
    .link (by decide +kernel) Page537.sums5369 <|
    .link (by decide +kernel) Page537.sums5370 <| .nil 5371,
    by decide +kernel⟩

noncomputable def list541 : List Wide := [Page541.cells5401,Page541.cells5402,Page541.cells5403,Page541.cells5404,Page541.cells5405,Page541.cells5406,Page541.cells5407,Page541.cells5408,Page541.cells5409,Page541.cells5410]

noncomputable def total541 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 323688271)),(.ofNat (nat_lit 323704281)),true⟩,⟨(.ofNat (nat_lit 1022150311)),(.ofNat (nat_lit 1022166321)),true⟩,⟨(.ofNat (nat_lit 45254035791250)),(.ofNat (nat_lit 45254035807260)),true⟩,⟨(.ofNat (nat_lit 16061987220110)),(.ofNat (nat_lit 16061987236121)),true⟩,⟨(.ofNat (nat_lit 3488086489995)),(.ofNat (nat_lit 3488086506006)),true⟩,⟨(.ofNat (nat_lit 5961701698036)),(.ofNat (nat_lit 5961701714046)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 698435643234350)),(.ofNat (nat_lit 698435643784031)),true⟩,⟨(.ofNat (nat_lit 247952501958938)),(.ofNat (nat_lit 247952502181585)),true⟩,⟨(.ofNat (nat_lit 53852691480288)),(.ofNat (nat_lit 53852691544731)),true⟩,⟨(.ofNat (nat_lit 90944722871356)),(.ofNat (nat_lit 90944722966013)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1594293)),(.ofNat (nat_lit 1610303)),true⟩,⟨(.ofNat (nat_lit 4451988)),(.ofNat (nat_lit 4467998)),true⟩,⟨(.ofNat (nat_lit 76082378041)),(.ofNat (nat_lit 76082394051)),true⟩,⟨(.ofNat (nat_lit 35259292505)),(.ofNat (nat_lit 35259308515)),true⟩,⟨(.ofNat (nat_lit 7457057007)),(.ofNat (nat_lit 7457073018)),true⟩,⟨(.ofNat (nat_lit 14711462131)),(.ofNat (nat_lit 14711478141)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1132429335014)),(.ofNat (nat_lit 1132429351929)),true⟩,⟨(.ofNat (nat_lit 507383180851)),(.ofNat (nat_lit 507383197272)),true⟩,⟨(.ofNat (nat_lit 105116023024)),(.ofNat (nat_lit 105116039117)),true⟩,⟨(.ofNat (nat_lit 204327425519)),(.ofNat (nat_lit 204327441692)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 64632468200591032171)),(.ofNat (nat_lit 64632468200591033534)),true⟩⟩

theorem page541 : Span 5401 5411 list541 total541 :=
  ⟨.link (by decide +kernel) Page541.sums5401 <|
    .link (by decide +kernel) Page541.sums5402 <|
    .link (by decide +kernel) Page541.sums5403 <|
    .link (by decide +kernel) Page541.sums5404 <|
    .link (by decide +kernel) Page541.sums5405 <|
    .link (by decide +kernel) Page541.sums5406 <|
    .link (by decide +kernel) Page541.sums5407 <|
    .link (by decide +kernel) Page541.sums5408 <|
    .link (by decide +kernel) Page541.sums5409 <|
    .link (by decide +kernel) Page541.sums5410 <| .nil 5411,
    by decide +kernel⟩

noncomputable def list545 : List Wide := [Page545.cells5441,Page545.cells5442,Page545.cells5443,Page545.cells5444,Page545.cells5445,Page545.cells5446,Page545.cells5447,Page545.cells5448,Page545.cells5449,Page545.cells5450]

noncomputable def total545 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 350233273)),(.ofNat (nat_lit 350249285)),true⟩,⟨(.ofNat (nat_lit 1081277318)),(.ofNat (nat_lit 1081293328)),true⟩,⟨(.ofNat (nat_lit 30231958408415)),(.ofNat (nat_lit 30231958424426)),true⟩,⟨(.ofNat (nat_lit 10637926459181)),(.ofNat (nat_lit 10637926475191)),true⟩,⟨(.ofNat (nat_lit 2363711756576)),(.ofNat (nat_lit 2363711772586)),true⟩,⟨(.ofNat (nat_lit 3917731196497)),(.ofNat (nat_lit 3917731212507)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 383846485693215)),(.ofNat (nat_lit 383846485965211)),true⟩,⟨(.ofNat (nat_lit 136285382850057)),(.ofNat (nat_lit 136285382968879)),true⟩,⟨(.ofNat (nat_lit 30212653116456)),(.ofNat (nat_lit 30212653157534)),true⟩,⟨(.ofNat (nat_lit 50012151444007)),(.ofNat (nat_lit 50012151499873)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 5638)),(.ofNat (nat_lit 10371)),true⟩,⟨(.negSucc (nat_lit 1469)),(.ofNat (nat_lit 14540)),true⟩,⟨(.ofNat (nat_lit 23524395)),(.ofNat (nat_lit 23540405)),true⟩,⟨(.ofNat (nat_lit 9769165)),(.ofNat (nat_lit 9785175)),true⟩,⟨(.ofNat (nat_lit 2678622)),(.ofNat (nat_lit 2694632)),true⟩,⟨(.ofNat (nat_lit 4216854)),(.ofNat (nat_lit 4232864)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 250267089)),(.ofNat (nat_lit 250283099)),true⟩,⟨(.ofNat (nat_lit 100040707)),(.ofNat (nat_lit 100056717)),true⟩,⟨(.ofNat (nat_lit 26921956)),(.ofNat (nat_lit 26937966)),true⟩,⟨(.ofNat (nat_lit 41304100)),(.ofNat (nat_lit 41320110)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 76743360975034165690)),(.ofNat (nat_lit 76743360975034167054)),true⟩⟩

theorem page545 : Span 5441 5451 list545 total545 :=
  ⟨.link (by decide +kernel) Page545.sums5441 <|
    .link (by decide +kernel) Page545.sums5442 <|
    .link (by decide +kernel) Page545.sums5443 <|
    .link (by decide +kernel) Page545.sums5444 <|
    .link (by decide +kernel) Page545.sums5445 <|
    .link (by decide +kernel) Page545.sums5446 <|
    .link (by decide +kernel) Page545.sums5447 <|
    .link (by decide +kernel) Page545.sums5448 <|
    .link (by decide +kernel) Page545.sums5449 <|
    .link (by decide +kernel) Page545.sums5450 <| .nil 5451,
    by decide +kernel⟩

noncomputable def list549 : List Wide := [Page549.cells5481,Page549.cells5482,Page549.cells5483,Page549.cells5484,Page549.cells5485,Page549.cells5486,Page549.cells5487,Page549.cells5488,Page549.cells5489,Page549.cells5490]

noncomputable def total549 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 344404797)),(.ofNat (nat_lit 344420808)),true⟩,⟨(.ofNat (nat_lit 1074146928)),(.ofNat (nat_lit 1074162938)),true⟩,⟨(.ofNat (nat_lit 31952090337694)),(.ofNat (nat_lit 31952090353705)),true⟩,⟨(.ofNat (nat_lit 11347496911706)),(.ofNat (nat_lit 11347496927717)),true⟩,⟨(.ofNat (nat_lit 2501758979537)),(.ofNat (nat_lit 2501758995547)),true⟩,⟨(.ofNat (nat_lit 4220656380603)),(.ofNat (nat_lit 4220656396615)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 438649609069040)),(.ofNat (nat_lit 438649609392095)),true⟩,⟨(.ofNat (nat_lit 156265112155304)),(.ofNat (nat_lit 156265112293071)),true⟩,⟨(.ofNat (nat_lit 34380768459901)),(.ofNat (nat_lit 34380768505150)),true⟩,⟨(.ofNat (nat_lit 57545247915326)),(.ofNat (nat_lit 57545247978281)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 893456)),(.ofNat (nat_lit 909466)),true⟩,⟨(.ofNat (nat_lit 2488990)),(.ofNat (nat_lit 2505000)),true⟩,⟨(.ofNat (nat_lit 17514330791)),(.ofNat (nat_lit 17514346801)),true⟩,⟨(.ofNat (nat_lit 7758194557)),(.ofNat (nat_lit 7758210567)),true⟩,⟨(.ofNat (nat_lit 2000361895)),(.ofNat (nat_lit 2000377905)),true⟩,⟨(.ofNat (nat_lit 3349299968)),(.ofNat (nat_lit 3349315978)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 220189600039)),(.ofNat (nat_lit 220189616197)),true⟩,⟨(.ofNat (nat_lit 93918735997)),(.ofNat (nat_lit 93918752072)),true⟩,⟨(.ofNat (nat_lit 23813180677)),(.ofNat (nat_lit 23813196703)),true⟩,⟨(.ofNat (nat_lit 38909802359)),(.ofNat (nat_lit 38909818397)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 68221163188313048888)),(.ofNat (nat_lit 68221163188313050254)),true⟩⟩

theorem page549 : Span 5481 5491 list549 total549 :=
  ⟨.link (by decide +kernel) Page549.sums5481 <|
    .link (by decide +kernel) Page549.sums5482 <|
    .link (by decide +kernel) Page549.sums5483 <|
    .link (by decide +kernel) Page549.sums5484 <|
    .link (by decide +kernel) Page549.sums5485 <|
    .link (by decide +kernel) Page549.sums5486 <|
    .link (by decide +kernel) Page549.sums5487 <|
    .link (by decide +kernel) Page549.sums5488 <|
    .link (by decide +kernel) Page549.sums5489 <|
    .link (by decide +kernel) Page549.sums5490 <| .nil 5491,
    by decide +kernel⟩

noncomputable def list553 : List Wide := [Page553.cells5521,Page553.cells5522,Page553.cells5523,Page553.cells5524,Page553.cells5525,Page553.cells5526,Page553.cells5527,Page553.cells5528,Page553.cells5529,Page553.cells5530]

noncomputable def total553 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 323566124)),(.ofNat (nat_lit 323582134)),true⟩,⟨(.ofNat (nat_lit 1019079084)),(.ofNat (nat_lit 1019095097)),true⟩,⟨(.ofNat (nat_lit 37203718722457)),(.ofNat (nat_lit 37203718738467)),true⟩,⟨(.ofNat (nat_lit 13257681757081)),(.ofNat (nat_lit 13257681773091)),true⟩,⟨(.ofNat (nat_lit 2890306576020)),(.ofNat (nat_lit 2890306592030)),true⟩,⟨(.ofNat (nat_lit 4930219188767)),(.ofNat (nat_lit 4930219204779)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 536925030788299)),(.ofNat (nat_lit 536925031195688)),true⟩,⟨(.ofNat (nat_lit 191324773638914)),(.ofNat (nat_lit 191324773808526)),true⟩,⟨(.ofNat (nat_lit 41712733291149)),(.ofNat (nat_lit 41712733343559)),true⟩,⟨(.ofNat (nat_lit 70318968703150)),(.ofNat (nat_lit 70318968777974)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1278889)),(.ofNat (nat_lit 1294899)),true⟩,⟨(.ofNat (nat_lit 3554292)),(.ofNat (nat_lit 3570302)),true⟩,⟨(.ofNat (nat_lit 33331712270)),(.ofNat (nat_lit 33331728280)),true⟩,⟨(.ofNat (nat_lit 15036431828)),(.ofNat (nat_lit 15036447838)),true⟩,⟨(.ofNat (nat_lit 3506295405)),(.ofNat (nat_lit 3506311415)),true⟩,⟨(.ofNat (nat_lit 6229400129)),(.ofNat (nat_lit 6229416139)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 442275064099)),(.ofNat (nat_lit 442275080430)),true⟩,⟨(.ofNat (nat_lit 192229115018)),(.ofNat (nat_lit 192229131169)),true⟩,⟨(.ofNat (nat_lit 43933085461)),(.ofNat (nat_lit 43933101504)),true⟩,⟨(.ofNat (nat_lit 76479052220)),(.ofNat (nat_lit 76479068286)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 60096261239024258716)),(.ofNat (nat_lit 60096261239024260082)),true⟩⟩

theorem page553 : Span 5521 5531 list553 total553 :=
  ⟨.link (by decide +kernel) Page553.sums5521 <|
    .link (by decide +kernel) Page553.sums5522 <|
    .link (by decide +kernel) Page553.sums5523 <|
    .link (by decide +kernel) Page553.sums5524 <|
    .link (by decide +kernel) Page553.sums5525 <|
    .link (by decide +kernel) Page553.sums5526 <|
    .link (by decide +kernel) Page553.sums5527 <|
    .link (by decide +kernel) Page553.sums5528 <|
    .link (by decide +kernel) Page553.sums5529 <|
    .link (by decide +kernel) Page553.sums5530 <| .nil 5531,
    by decide +kernel⟩

noncomputable def list557 : List Wide := [Page557.cells5561,Page557.cells5562,Page557.cells5563,Page557.cells5564,Page557.cells5565,Page557.cells5566,Page557.cells5567,Page557.cells5568,Page557.cells5569,Page557.cells5570]

noncomputable def total557 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 208478058)),(.ofNat (nat_lit 208494068)),true⟩,⟨(.ofNat (nat_lit 659949429)),(.ofNat (nat_lit 659965440)),true⟩,⟨(.ofNat (nat_lit 25343190238609)),(.ofNat (nat_lit 25343190254620)),true⟩,⟨(.ofNat (nat_lit 9044813864093)),(.ofNat (nat_lit 9044813880103)),true⟩,⟨(.ofNat (nat_lit 1946683187603)),(.ofNat (nat_lit 1946683203613)),true⟩,⟨(.ofNat (nat_lit 3370920234198)),(.ofNat (nat_lit 3370920250208)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 380210497281600)),(.ofNat (nat_lit 380210497582719)),true⟩,⟨(.ofNat (nat_lit 135519818036868)),(.ofNat (nat_lit 135519818164131)),true⟩,⟨(.ofNat (nat_lit 29282950091717)),(.ofNat (nat_lit 29282950133815)),true⟩,⟨(.ofNat (nat_lit 49845611889928)),(.ofNat (nat_lit 49845611948436)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 50374)),(.ofNat (nat_lit 66384)),true⟩,⟨(.ofNat (nat_lit 166261)),(.ofNat (nat_lit 182271)),true⟩,⟨(.ofNat (nat_lit 4884301132)),(.ofNat (nat_lit 4884317142)),true⟩,⟨(.ofNat (nat_lit 2245063628)),(.ofNat (nat_lit 2245079638)),true⟩,⟨(.ofNat (nat_lit 459853971)),(.ofNat (nat_lit 459869981)),true⟩,⟨(.ofNat (nat_lit 934684171)),(.ofNat (nat_lit 934700181)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 68741083480)),(.ofNat (nat_lit 68741099551)),true⟩,⟨(.ofNat (nat_lit 30525335065)),(.ofNat (nat_lit 30525351102)),true⟩,⟨(.ofNat (nat_lit 6131271826)),(.ofNat (nat_lit 6131287842)),true⟩,⟨(.ofNat (nat_lit 12257675744)),(.ofNat (nat_lit 12257691766)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 44671058157559277406)),(.ofNat (nat_lit 44671058157559278768)),true⟩⟩

theorem page557 : Span 5561 5571 list557 total557 :=
  ⟨.link (by decide +kernel) Page557.sums5561 <|
    .link (by decide +kernel) Page557.sums5562 <|
    .link (by decide +kernel) Page557.sums5563 <|
    .link (by decide +kernel) Page557.sums5564 <|
    .link (by decide +kernel) Page557.sums5565 <|
    .link (by decide +kernel) Page557.sums5566 <|
    .link (by decide +kernel) Page557.sums5567 <|
    .link (by decide +kernel) Page557.sums5568 <|
    .link (by decide +kernel) Page557.sums5569 <|
    .link (by decide +kernel) Page557.sums5570 <| .nil 5571,
    by decide +kernel⟩

noncomputable def list561 : List Wide := [Page561.cells5601,Page561.cells5602,Page561.cells5603,Page561.cells5604,Page561.cells5605,Page561.cells5606,Page561.cells5607,Page561.cells5608,Page561.cells5609,Page561.cells5610]

noncomputable def total561 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 275843964)),(.ofNat (nat_lit 275859975)),true⟩,⟨(.ofNat (nat_lit 877993772)),(.ofNat (nat_lit 878009783)),true⟩,⟨(.ofNat (nat_lit 41071932589940)),(.ofNat (nat_lit 41071932605950)),true⟩,⟨(.ofNat (nat_lit 14622410323017)),(.ofNat (nat_lit 14622410339027)),true⟩,⟨(.ofNat (nat_lit 3147446694432)),(.ofNat (nat_lit 3147446710442)),true⟩,⟨(.ofNat (nat_lit 5420325638706)),(.ofNat (nat_lit 5420325654716)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 632443576698874)),(.ofNat (nat_lit 632443577198946)),true⟩,⟨(.ofNat (nat_lit 224818562819912)),(.ofNat (nat_lit 224818563023522)),true⟩,⟨(.ofNat (nat_lit 48543542161592)),(.ofNat (nat_lit 48543542221404)),true⟩,⟨(.ofNat (nat_lit 82331967895365)),(.ofNat (nat_lit 82331967982637)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 42458)),(.ofNat (nat_lit 58468)),true⟩,⟨(.ofNat (nat_lit 150796)),(.ofNat (nat_lit 166806)),true⟩,⟨(.ofNat (nat_lit 9137951814)),(.ofNat (nat_lit 9137967824)),true⟩,⟨(.ofNat (nat_lit 4041744905)),(.ofNat (nat_lit 4041760915)),true⟩,⟨(.ofNat (nat_lit 823763021)),(.ofNat (nat_lit 823779031)),true⟩,⟨(.ofNat (nat_lit 1581762548)),(.ofNat (nat_lit 1581778558)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 127621985588)),(.ofNat (nat_lit 127622001703)),true⟩,⟨(.ofNat (nat_lit 54678193042)),(.ofNat (nat_lit 54678209099)),true⟩,⟨(.ofNat (nat_lit 10913570264)),(.ofNat (nat_lit 10913586282)),true⟩,⟨(.ofNat (nat_lit 20704518679)),(.ofNat (nat_lit 20704534707)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 48793025018273280758)),(.ofNat (nat_lit 48793025018273282122)),true⟩⟩

theorem page561 : Span 5601 5611 list561 total561 :=
  ⟨.link (by decide +kernel) Page561.sums5601 <|
    .link (by decide +kernel) Page561.sums5602 <|
    .link (by decide +kernel) Page561.sums5603 <|
    .link (by decide +kernel) Page561.sums5604 <|
    .link (by decide +kernel) Page561.sums5605 <|
    .link (by decide +kernel) Page561.sums5606 <|
    .link (by decide +kernel) Page561.sums5607 <|
    .link (by decide +kernel) Page561.sums5608 <|
    .link (by decide +kernel) Page561.sums5609 <|
    .link (by decide +kernel) Page561.sums5610 <| .nil 5611,
    by decide +kernel⟩

noncomputable def list565 : List Wide := [Page565.cells5641,Page565.cells5642,Page565.cells5643,Page565.cells5644,Page565.cells5645,Page565.cells5646,Page565.cells5647,Page565.cells5648,Page565.cells5649,Page565.cells5650]

noncomputable def total565 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 261816718)),(.ofNat (nat_lit 261832728)),true⟩,⟨(.ofNat (nat_lit 834619856)),(.ofNat (nat_lit 834635867)),true⟩,⟨(.ofNat (nat_lit 43798850731615)),(.ofNat (nat_lit 43798850747626)),true⟩,⟨(.ofNat (nat_lit 15583652837724)),(.ofNat (nat_lit 15583652853735)),true⟩,⟨(.ofNat (nat_lit 3352926749851)),(.ofNat (nat_lit 3352926765861)),true⟩,⟨(.ofNat (nat_lit 5761678293447)),(.ofNat (nat_lit 5761678309457)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 684220734118978)),(.ofNat (nat_lit 684220734666607)),true⟩,⟨(.ofNat (nat_lit 242927284106379)),(.ofNat (nat_lit 242927284327574)),true⟩,⟨(.ofNat (nat_lit 52414534017560)),(.ofNat (nat_lit 52414534081340)),true⟩,⟨(.ofNat (nat_lit 88763243833632)),(.ofNat (nat_lit 88763243927327)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2036463)),(.ofNat (nat_lit 2052473)),true⟩,⟨(.ofNat (nat_lit 5691105)),(.ofNat (nat_lit 5707115)),true⟩,⟨(.ofNat (nat_lit 87761700651)),(.ofNat (nat_lit 87761716661)),true⟩,⟨(.ofNat (nat_lit 38491594722)),(.ofNat (nat_lit 38491610732)),true⟩,⟨(.ofNat (nat_lit 7860009063)),(.ofNat (nat_lit 7860025073)),true⟩,⟨(.ofNat (nat_lit 14763732073)),(.ofNat (nat_lit 14763748083)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1227097967204)),(.ofNat (nat_lit 1227097984380)),true⟩,⟨(.ofNat (nat_lit 518784169605)),(.ofNat (nat_lit 518784186107)),true⟩,⟨(.ofNat (nat_lit 102748216850)),(.ofNat (nat_lit 102748232959)),true⟩,⟨(.ofNat (nat_lit 191001359847)),(.ofNat (nat_lit 191001376038)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 44161635125368460325)),(.ofNat (nat_lit 44161635125368461690)),true⟩⟩

theorem page565 : Span 5641 5651 list565 total565 :=
  ⟨.link (by decide +kernel) Page565.sums5641 <|
    .link (by decide +kernel) Page565.sums5642 <|
    .link (by decide +kernel) Page565.sums5643 <|
    .link (by decide +kernel) Page565.sums5644 <|
    .link (by decide +kernel) Page565.sums5645 <|
    .link (by decide +kernel) Page565.sums5646 <|
    .link (by decide +kernel) Page565.sums5647 <|
    .link (by decide +kernel) Page565.sums5648 <|
    .link (by decide +kernel) Page565.sums5649 <|
    .link (by decide +kernel) Page565.sums5650 <| .nil 5651,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

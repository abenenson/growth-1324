module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part000
public import Growth1324.Lower.Data.Facts.Slope.Part004

/-! # Spans of pages 0 and 4

Requires `autoImplicit = false`. The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.SpanTrial
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list000 : List Wide := [Page000.cells0,Page000.cells1,Page000.cells2,Page000.cells3,Page000.cells4,Page000.cells5,Page000.cells6,Page000.cells7,Page000.cells8,Page000.cells9]

noncomputable def total000 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 494097276485507821)),(.ofNat (nat_lit 494097276485539517)),true⟩,⟨(.ofNat (nat_lit 312780720562248442)),(.ofNat (nat_lit 312780720562280141)),true⟩,⟨(.ofNat (nat_lit 10898667771016346685)),(.ofNat (nat_lit 10898667771016378380)),true⟩,⟨(.ofNat (nat_lit 3937786942977363519)),(.ofNat (nat_lit 3937786942977395215)),true⟩,⟨(.ofNat (nat_lit 843477703080994416)),(.ofNat (nat_lit 843477703081026109)),true⟩,⟨(.ofNat (nat_lit 1443939525814816080)),(.ofNat (nat_lit 1443939525814847774)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.ofNat (nat_lit 30884099466370916403)),(.ofNat (nat_lit 30884099493586100985)),true⟩,⟨(.ofNat (nat_lit 11935221717467503602)),(.ofNat (nat_lit 11935221731763795655)),true⟩,⟨(.ofNat (nat_lit 2690175300783644341)),(.ofNat (nat_lit 2690175304890483057)),true⟩,⟨(.ofNat (nat_lit 4593685352455521795)),(.ofNat (nat_lit 4593685358742887868)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 23555210697750314)),(.ofNat (nat_lit 23555210697782006)),true⟩,⟨(.ofNat (nat_lit 18694647599240732)),(.ofNat (nat_lit 18694647599272423)),true⟩,⟨(.ofNat (nat_lit 357790977703815729)),(.ofNat (nat_lit 357790977703847420)),true⟩,⟨(.ofNat (nat_lit 137443538279707713)),(.ofNat (nat_lit 137443538279739404)),true⟩,⟨(.ofNat (nat_lit 32787102144206332)),(.ofNat (nat_lit 32787102144238026)),true⟩,⟨(.ofNat (nat_lit 50990394682779268)),(.ofNat (nat_lit 50990394682810959)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.ofNat (nat_lit 1658946354824451393)),(.ofNat (nat_lit 1658946356050779971)),true⟩,⟨(.ofNat (nat_lit 539928029549428704)),(.ofNat (nat_lit 539928029964569502)),true⟩,⟨(.ofNat (nat_lit 114406864613558329)),(.ofNat (nat_lit 114406864721215172)),true⟩,⟨(.ofNat (nat_lit 175626294826250794)),(.ofNat (nat_lit 175626294986511435)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 504178453420968955451)),(.ofNat (nat_lit 504178453420968958144)),true⟩⟩

theorem page000 : Span 0 10 list000 total000 :=
  ⟨.link (by decide +kernel) Page000.sums0 <|
    .link (by decide +kernel) Page000.sums1 <|
    .link (by decide +kernel) Page000.sums2 <|
    .link (by decide +kernel) Page000.sums3 <|
    .link (by decide +kernel) Page000.sums4 <|
    .link (by decide +kernel) Page000.sums5 <|
    .link (by decide +kernel) Page000.sums6 <|
    .link (by decide +kernel) Page000.sums7 <|
    .link (by decide +kernel) Page000.sums8 <|
    .link (by decide +kernel) Page000.sums9 <| .nil 10,
    by decide +kernel⟩

noncomputable def list004 : List Wide := [Page004.cells40,Page004.cells41,Page004.cells42,Page004.cells43,Page004.cells44,Page004.cells45,Page004.cells46,Page004.cells47,Page004.cells48,Page004.cells49]

noncomputable def total004 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 253215114701190)),(.ofNat (nat_lit 253215114733207)),true⟩,⟨(.ofNat (nat_lit 425465814015801)),(.ofNat (nat_lit 425465814047820)),true⟩,⟨(.ofNat (nat_lit 105654686437902655)),(.ofNat (nat_lit 105654686437934670)),true⟩,⟨(.ofNat (nat_lit 39593410726443372)),(.ofNat (nat_lit 39593410726475388)),true⟩,⟨(.ofNat (nat_lit 8751746315180076)),(.ofNat (nat_lit 8751746315212091)),true⟩,⟨(.ofNat (nat_lit 15561417648934575)),(.ofNat (nat_lit 15561417648966590)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 666877125536669317)),(.ofNat (nat_lit 666877125959679476)),true⟩,⟨(.ofNat (nat_lit 251743157181528984)),(.ofNat (nat_lit 251743157376099898)),true⟩,⟨(.ofNat (nat_lit 55944808120032479)),(.ofNat (nat_lit 55944808170286800)),true⟩,⟨(.ofNat (nat_lit 96930818079812053)),(.ofNat (nat_lit 96930818159981931)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 101321250827562)),(.ofNat (nat_lit 101321250859576)),true⟩,⟨(.ofNat (nat_lit 153840466798078)),(.ofNat (nat_lit 153840466830091)),true⟩,⟨(.ofNat (nat_lit 10264974731007325)),(.ofNat (nat_lit 10264974731039335)),true⟩,⟨(.ofNat (nat_lit 4581436453886408)),(.ofNat (nat_lit 4581436453918420)),true⟩,⟨(.ofNat (nat_lit 978084671329166)),(.ofNat (nat_lit 978084671361182)),true⟩,⟨(.ofNat (nat_lit 1909142501141018)),(.ofNat (nat_lit 1909142501173030)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 63331179430466195)),(.ofNat (nat_lit 63331179470455138)),true⟩,⟨(.ofNat (nat_lit 25567057120033932)),(.ofNat (nat_lit 25567057136140679)),true⟩,⟨(.ofNat (nat_lit 5007138924491383)),(.ofNat (nat_lit 5007138927642759)),true⟩,⟨(.ofNat (nat_lit 9477095749142213)),(.ofNat (nat_lit 9477095755136334)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 457827408215417670279)),(.ofNat (nat_lit 457827408215417673000)),true⟩⟩

theorem page004 : Span 40 50 list004 total004 :=
  ⟨.link (by decide +kernel) Page004.sums40 <|
    .link (by decide +kernel) Page004.sums41 <|
    .link (by decide +kernel) Page004.sums42 <|
    .link (by decide +kernel) Page004.sums43 <|
    .link (by decide +kernel) Page004.sums44 <|
    .link (by decide +kernel) Page004.sums45 <|
    .link (by decide +kernel) Page004.sums46 <|
    .link (by decide +kernel) Page004.sums47 <|
    .link (by decide +kernel) Page004.sums48 <|
    .link (by decide +kernel) Page004.sums49 <| .nil 50,
    by decide +kernel⟩

end Domino.Motif.Bind.SpanTrial

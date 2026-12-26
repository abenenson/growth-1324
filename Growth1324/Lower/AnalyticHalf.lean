module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.AllPages
public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromSpan
public import Growth1324.Lower.Analytic.Slope.Sum.Pages.FinalTotal

/-! # The slope half

-/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial Eight.Arith
open Rule.Real (commonRates)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def slopeList : List Wide :=
  Spans.listB00++(Spans.listB01++(Spans.listB02++(Spans.listB03++(Spans.listB04++(Spans.listB05++(Spans.listB06++(Spans.listB07++(Spans.listB08++(Spans.listB09++(Spans.listB10++(Spans.listB11++(Spans.listB12++(Spans.listB13++(Spans.listB14++(Spans.listB15)))))))))))))))

theorem slope_span : Span 0 6860 slopeList slopeTotal :=
  have h := Spans.block00.next <|
    Spans.block01.next <|
    Spans.block02.next <|
    Spans.block03.next <|
    Spans.block04.next <|
    Spans.block05.next <|
    Spans.block06.next <|
    Spans.block07.next <|
    Spans.block08.next <|
    Spans.block09.next <|
    Spans.block10.next <|
    Spans.block11.next <|
    Spans.block12.next <|
    Spans.block13.next <|
    Spans.block14.next <| Spans.block15
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

/-- THE SLOPE HALF: at the common rates every law packet on the menu rises. -/
theorem slope_rising {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) : Join.Rising P.law :=
  rising_of_span rates slope_span slope_accepted

end Domino.Motif.Bind

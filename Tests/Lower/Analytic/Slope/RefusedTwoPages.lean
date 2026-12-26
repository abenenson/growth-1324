module

public import Tests.Support.Lower.TwoPageSpans
public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromSpan

/-! # The block form of the joined pages, on page 0

Requires `autoImplicit = false`. Page 0 in two halves, joined as two neighbouring pages are, and the shape of the last theorem. -/
@[expose] public section
namespace Domino.Motif.Bind.SpanTrial
open Finset Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial Eight.Arith
open Rule.Real (commonRates)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000

def left : List Wide := [Page000.cells0,Page000.cells1,Page000.cells2,Page000.cells3,Page000.cells4]
def right : List Wide := [Page000.cells5,Page000.cells6,Page000.cells7,Page000.cells8,Page000.cells9]

theorem leftSpan : Span 0 5 left (total left) :=
  ⟨.link (by decide +kernel) Page000.sums0 <|
    .link (by decide +kernel) Page000.sums1 <|
    .link (by decide +kernel) Page000.sums2 <|
    .link (by decide +kernel) Page000.sums3 <|
    .link (by decide +kernel) Page000.sums4 <| .nil 5,rfl⟩
theorem rightSpan : Span 5 10 right (total right) :=
  ⟨.link (by decide +kernel) Page000.sums5 <|
    .link (by decide +kernel) Page000.sums6 <|
    .link (by decide +kernel) Page000.sums7 <|
    .link (by decide +kernel) Page000.sums8 <|
    .link (by decide +kernel) Page000.sums9 <| .nil 10,rfl⟩

def both : List Wide := left++(right)

theorem block : Span 0 10 both total000 :=
  have h := leftSpan.next <| rightSpan
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

/-- A full span and an accepted total give `Join.Rising` via `rising_of_span` at the common rates. -/
theorem shape {l : List Wide} {s : Wide} (span : Span 0 6860 l s)
    (accepted : passes (tested (totalBox s.mass) (closeWide s) lineCells headCell) = true)
    {P : LawPacket Rule.Real.menu} (rates : P.rates = commonRates) : Join.Rising P.law :=
  rising_of_span rates span accepted

/-- The final test runs in the kernel. Two pages are far from the whole, and it says no. -/
theorem two_pages_refused : passes (tested (totalBox (wideAdd total000 total004).mass) (closeWide (wideAdd total000 total004))
    lineCells headCell) = false := by decide +kernel

end
end Domino.Motif.Bind.SpanTrial

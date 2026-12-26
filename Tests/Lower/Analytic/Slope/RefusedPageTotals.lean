module

public import Tests.Support.Lower.TwoPageSpans

/-! # What the join refuses

Requires `autoImplicit = false`. Five refusals are theorems. The last one is an unnamed example with its exact message, so a replay does not see it. -/
@[expose] public section
namespace Domino.Motif.Bind.SpanTrial
open Eight.Trajectory.SlopePage (Wide)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000

/-- The total with one end raised by one. -/
def raised (s : Wide) : Wide := ⟨s.prom,s.stop,⟨s.mass.lo+1,s.mass.hi,s.mass.ok⟩⟩

theorem raised_refused : decide (total list000 = raised total000) = false := by decide +kernel
theorem flag_refused : decide (total list000 = ⟨total000.prom,total000.stop,⟨total000.mass.lo,total000.mass.hi,false⟩⟩) = false := by
  decide +kernel
/-- One chunk left out. -/
theorem short_refused : decide (total list000.tail = total000) = false := by decide +kernel
/-- The cells of another page. -/
theorem other_refused : decide (total list004 = total000) = false := by decide +kernel
/-- The places of chunk 1 are not those of chunk 0. -/
theorem shifted_refused : decide (mixedPlaces 1 = mixedPlaces 0) = false := by decide +kernel
theorem widths : (mixedPlaces 0).length = 9 ∧ (mixedPlaces 5139).length = 10 ∧ (mixedPlaces 5140).length = 8 ∧
    (mixedPlaces 5141).length = 5 ∧ (mixedPlaces 6858).length = 5 ∧ (mixedPlaces 6859).length = 2 ∧
    mixedPlaces 5140 = List.range' 51400 8 ∧ mixedPlaces 5141 = List.range' 51408 5 ∧
    mixedPlaces 6859 = List.range' 59998 2 := by decide +kernel

/-- error: Type mismatch
  page004
has type
  Span 40 50 list004 total004
but is expected to have type
  Span 10 50 list004 total004 -/
#guard_msgs in example : Span 10 50 list004 total004 := page004

end
end Domino.Motif.Bind.SpanTrial

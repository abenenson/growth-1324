import Tests.Paper.DependencyGuard
import Growth1324.Lower.Bound

namespace PaperLowerNegative

opaque hiddenBound : (11000001 / 1000000 : ℝ) ≤ Domino.stanleyWilf1324 := lower_end

theorem viaOpaque : (11000001 / 1000000 : ℝ) ≤ Domino.stanleyWilf1324 :=
  hiddenBound

/-- info: 'PaperLowerNegative.viaOpaque' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms viaOpaque

/-- error: paper proof reaches lower_end -/
#guard_msgs in
run_cmd PaperDependency.check ``PaperLowerNegative.viaOpaque

end PaperLowerNegative

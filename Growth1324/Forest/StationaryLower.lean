module

public import Growth1324.Forest.EdgeBound
public import Growth1324.Forest.ProjectedEntropy
public import Growth1324.Forest.StationaryLower.Approximation
public import Growth1324.Forest.StationaryLower.Lift

@[expose] public section

/-!
# A matching law attaining at least the logarithmic growth rate

`lift_law` transforms a finite complete-pair table into a stationary law.
It concatenates independent expansions and takes a uniform origin. Each row
retains half the origins in every block, giving a uniform phase in that row.
The equal forest marginals then give the same law for the two conditioned streams.
The score is the table's conditional entropy divided by the number of opens in one row.

`exists_approx` applies this identity to the finite lower bounds.
`exists_score_ge_log` passes to a maximum using `ProjectedEntropy.attained`.
-/

namespace Growth1324.Forest.StationaryLower
open RowLaw ProjectedEntropy

/-- Complete pairs give matching laws arbitrarily close to the growth lower bound. -/
theorem exists_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ P ∈ matching, Real.log Strip.L - ε ≤ score P 0 := by
  obtain ⟨_, _, _, _, _, ht, h, lower⟩ := finite_approximation hε
  obtain ⟨P,hP,e⟩ := lift_law ht h
  exact ⟨P, hP, lower.trans_eq e.symm⟩

theorem matching_nonempty : matching.Nonempty := by
  obtain ⟨P,hP,_⟩ := exists_approx 1 zero_lt_one
  exact ⟨P,hP⟩

/-- Some matching stationary law scores at least the logarithmic growth rate. -/
theorem exists_score_ge_log : ∃ P ∈ matching, Real.log Strip.L ≤ score P 0 :=
  maximize exists_approx

end Growth1324.Forest.StationaryLower

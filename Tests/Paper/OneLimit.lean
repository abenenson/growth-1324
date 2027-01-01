module

public import Growth1324.Forest.Strip
public import Growth1324.Shared.Radius

@[expose] public section

/-! # The lower and the upper bound are about the same number L -/

/-- The common limit `Forest.Strip.L` equals `Domino.stanleyWilf1324`, the name used in the paper's chain estimates.
Both are the limit of the numbers a_n^(1/n). -/
theorem PaperLower.limit_eq : Growth1324.Forest.Strip.L = Domino.stanleyWilf1324 := by
  refine tendsto_nhds_unique Growth1324.Forest.Strip.root_limit ?_
  rw [Growth1324.roots_eq_domino]
  exact Domino.tendsto_ordinary

/-- info: 'PaperLower.limit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.limit_eq

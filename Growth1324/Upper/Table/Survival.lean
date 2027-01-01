module

public import Growth1324.Upper.Table.Descents

@[expose] public section

/-! # Survival

**What the code computes.** The first command computes the survival values at the sites for all
forests with at most nine vertices, and the second one the values of the seven gaps. Both use the
table and the numbers of the modules before, and nothing else. The proof does not rely on them:
the kernel receives finished numbers, and the theorems below say that these satisfy their
equations exactly, with every rounding. The kernel proves them by its own calculation. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

packed_survival

packed_gaps

/-- The survival values at the site `i`. -/
noncomputable def survivalValue (i : Nat) : Nat := survivalValues.get (Nat.div i 2)

/-- The values of the gap `g`, from 1 to 7, at the site `i`. -/
noncomputable def gapValue (g i : Nat) : Nat := gapValues.get (Nat.add (Nat.mul 4 i) g)

noncomputable def survivalData : SurvivalData where
  layout := layout9
  prices := prices
  mask := fields9
  ones := ones9
  guard := guard9
  wide := wide14
  s := givenS
  alpha := givenAlpha
  q := givenQ.get

/-- For the eight sites `16 n`, `16 n + 2`, …, `16 n + 14`: the survival values and the values of
the first gap satisfy their equations, and the first function plus `1/2` lies between 0 and 1. -/
noncomputable def survivalBatch (n : Nat) : Bool := allBelow 8 fun j =>
  survivalOK survivalData endColumn zeroColumn survivalValue (gapValue 1) (16 * n + 2 * j)

theorem survival_0 : survivalBatch 0 = true := by decide +kernel
theorem survival_1 : survivalBatch 1 = true := by decide +kernel
theorem survival_2 : survivalBatch 2 = true := by decide +kernel
theorem survival_3 : survivalBatch 3 = true := by decide +kernel
theorem survival_4 : survivalBatch 4 = true := by decide +kernel
theorem survival_5 : survivalBatch 5 = true := by decide +kernel
theorem survival_6 : survivalBatch 6 = true := by decide +kernel
theorem survival_7 : survivalBatch 7 = true := by decide +kernel
theorem survival_8 : survivalBatch 8 = true := by decide +kernel
theorem survival_9 : survivalBatch 9 = true := by decide +kernel
theorem survival_10 : survivalBatch 10 = true := by decide +kernel
theorem survival_11 : survivalBatch 11 = true := by decide +kernel
theorem survival_12 : survivalBatch 12 = true := by decide +kernel
theorem survival_13 : survivalBatch 13 = true := by decide +kernel
theorem survival_14 : survivalBatch 14 = true := by decide +kernel
theorem survival_15 : survivalBatch 15 = true := by decide +kernel
theorem survival_16 : survivalBatch 16 = true := by decide +kernel
theorem survival_17 : survivalBatch 17 = true := by decide +kernel
theorem survival_18 : survivalBatch 18 = true := by decide +kernel
theorem survival_19 : survivalBatch 19 = true := by decide +kernel
theorem survival_20 : survivalBatch 20 = true := by decide +kernel
theorem survival_21 : survivalBatch 21 = true := by decide +kernel
theorem survival_22 : survivalBatch 22 = true := by decide +kernel
theorem survival_23 : survivalBatch 23 = true := by decide +kernel
theorem survival_24 : survivalBatch 24 = true := by decide +kernel
theorem survival_25 : survivalBatch 25 = true := by decide +kernel
theorem survival_26 : survivalBatch 26 = true := by decide +kernel
theorem survival_27 : survivalBatch 27 = true := by decide +kernel
theorem survival_28 : survivalBatch 28 = true := by decide +kernel
theorem survival_29 : survivalBatch 29 = true := by decide +kernel
theorem survival_30 : survivalBatch 30 = true := by decide +kernel
theorem survival_31 : survivalBatch 31 = true := by decide +kernel

end Growth1324.Upper.Table

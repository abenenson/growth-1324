module

public import Growth1324.Upper.Table.Masks

@[expose] public section

/-! # First descents

**What the code computes.** The command computes, from the table alone, the columns of the first
descents for all forests with at most eight vertices. The proof does not rely on it: the kernel
receives finished numbers, and the theorems below say that they satisfy the equations for first
descents exactly, with every rounding. The kernel proves them by its own calculation. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

packed_descents

/-- The column of the state `i` with the end state `fallen i g ≠ 0`: the values `D` for an odd
state, and `H` for an even one. -/
noncomputable def endColumn (i g : Nat) : Nat := endColumns.get (Nat.add (Nat.mul 8 i) g)

/-- The column of the state `i` with the end state 0. -/
noncomputable def zeroColumn (i : Nat) : Nat := zeroColumns.get i

noncomputable def descentData : DescentData where
  mask := fields8
  layout := layout8
  ups := ups
  s := givenS
  alpha := givenAlpha
  q := givenQ.get

/-- The equations for 32 states: those from which an opening leads to the states `32 n + 1`,
`32 n + 3`, …, `32 n + 31`. -/
noncomputable def descentBatch (n : Nat) : Bool :=
  allBelow 16 fun j => descentOK descentData endColumn zeroColumn (32 * n + 2 * j + 1)

/-- `1/2 · (2/3)^a` for the forests of size `a`, rounded down. -/
def halfPowers : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | m :: r, a, x =>
    halfPowers r (a + 1) (Nat.add x (Nat.mul (Nat.div (576460752303423488 * 2 ^ a) (3 ^ a)) m))

/-- At every site the value for the end state 0 is at most `1/2 · (2/3)^|F|`. -/
theorem zero_bounds : allBelow 256 (fun n => fieldsLe guard8 (zeroColumn (2 * n))
    (halfPowers onesBySize 0 0)) = true := by decide +kernel

theorem descents_0 : descentBatch 0 = true := by decide +kernel
theorem descents_1 : descentBatch 1 = true := by decide +kernel
theorem descents_2 : descentBatch 2 = true := by decide +kernel
theorem descents_3 : descentBatch 3 = true := by decide +kernel
theorem descents_4 : descentBatch 4 = true := by decide +kernel
theorem descents_5 : descentBatch 5 = true := by decide +kernel
theorem descents_6 : descentBatch 6 = true := by decide +kernel
theorem descents_7 : descentBatch 7 = true := by decide +kernel
theorem descents_8 : descentBatch 8 = true := by decide +kernel
theorem descents_9 : descentBatch 9 = true := by decide +kernel
theorem descents_10 : descentBatch 10 = true := by decide +kernel
theorem descents_11 : descentBatch 11 = true := by decide +kernel
theorem descents_12 : descentBatch 12 = true := by decide +kernel
theorem descents_13 : descentBatch 13 = true := by decide +kernel
theorem descents_14 : descentBatch 14 = true := by decide +kernel
theorem descents_15 : descentBatch 15 = true := by decide +kernel

end Growth1324.Upper.Table

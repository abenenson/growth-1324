module

public import Growth1324.Lower.Finite.Rates.AllRates

/-! Accepted and refused reads on the same positions, including a missing promotion. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored.Refusals

noncomputable def changed (i delta j : ℕ) : ℕ :=
  if j = i then allData i + delta else allData j

noncomputable def erased (i j : ℕ) : ℕ := if j = i then 0 else allData j

/-- Keep the position tag and all of the numerical columns, replacing only the key. -/
noncomputable def relabel (j : ℕ) : ℕ :=
  if j = 1 then allData 1 - (nameKey (allData 1) <<< 32) + (nameKey (allData 2) <<< 32)
  else allData j

noncomputable def rootCap : Bool := check (changed 0 (2^1280)) 0

theorem rootCap_pair : check (changed 0 0) 0 = true ∧ rootCap = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (rootCap = true) = true → decide (rootCap = true) = true
-/
#guard_msgs in
example : rootCap = true := by decide +kernel

noncomputable def nextCap : Bool := check (changed 0 (2^1344)) 0

theorem nextCap_pair : check (changed 0 0) 0 = true ∧ nextCap = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (nextCap = true) = true → decide (nextCap = true) = true
-/
#guard_msgs in
example : nextCap = true := by decide +kernel

noncomputable def headerCap : Bool := check (changed 0 (2^160)) 0

theorem headerCap_pair : check (changed 0 0) 0 = true ∧ headerCap = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (headerCap = true) = true → decide (headerCap = true) = true
-/
#guard_msgs in
example : headerCap = true := by decide +kernel

/-- A unit increase is admissible under the envelope. The leaf equality also matters. -/
def leafTest (data : ℕ → ℕ) := check data 1 &&
  Nat.beq (PackedSite.rateAt (row (data 1)) false 0) 1523384976552

theorem leaf_local : check (changed 1 (2^320)) 1 = true := by decide +kernel

noncomputable def leafRate : Bool := leafTest (changed 1 (2^320))

theorem leafRate_pair : leafTest (changed 1 0) = true ∧ leafRate = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (leafRate = true) = true → decide (leafRate = true) = true
-/
#guard_msgs in
example : leafRate = true := by decide +kernel

/-- The same distinction for the other mode at depth four of the empty label. -/
def nilTest (data : ℕ → ℕ) := check data 0 && PackedSite.nilOK (book data)

theorem nil_local : check (changed 0 (2^896)) 0 = true := by decide +kernel

noncomputable def otherMode : Bool := nilTest (changed 0 (2^896))

theorem otherMode_pair : nilTest (changed 0 0) = true ∧ otherMode = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (otherMode = true) = true → decide (otherMode = true) = true
-/
#guard_msgs in
example : otherMode = true := by decide +kernel

noncomputable def overHigh : Bool := check (changed 1 (2^363)) 1

theorem overHigh_pair : check (changed 1 0) 1 = true ∧ overHigh = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (overHigh = true) = true → decide (overHigh = true) = true
-/
#guard_msgs in
example : overHigh = true := by decide +kernel

noncomputable def wrongKey : Bool := check (relabel) 1

theorem wrongKey_pair : check (allData) 1 = true ∧ wrongKey = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (wrongKey = true) = true → decide (wrongKey = true) = true
-/
#guard_msgs in
example : wrongKey = true := by decide +kernel

noncomputable def missing : Bool := check (erased 59999) 59999

theorem missing_pair : check (erased 60000) 59999 = true ∧ missing = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (missing = true) = true → decide (missing = true) = true
-/
#guard_msgs in
example : missing = true := by decide +kernel

noncomputable def missingParent : Bool := check (erased 0) 1

theorem missingParent_pair : check (erased 2) 1 = true ∧ missingParent = false := by decide +kernel

/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (missingParent = true) = true → decide (missingParent = true) = true
-/
#guard_msgs in
example : missingParent = true := by decide +kernel

end Domino.Motif.Bind.Rule.Real.Stored.Refusals

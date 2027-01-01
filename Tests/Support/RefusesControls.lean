module

public import Lean.Elab.Tactic.BuiltinTactic
public import Tests.Support.Refuses

@[expose] public section

/-! # Controls for `refuses`

The first part has refusals that the tactic has to accept. In the second part the tactic has to report a fault. -/

namespace Growth1324.Tests

variable {P Q : Nat → Prop} {a b : Nat}

structure Pair where
  left : Nat
  right : Nat

def pair : Pair := ⟨0,1⟩

/-! ## Accepted -/

/-- A variable of another type. The goal is the same afterwards. -/
example (ok : P a) (_bad : P b) : P a := by
  refuses exact _bad
  exact ok

/-- A wrong argument, and two wrong arguments. -/
example (p : P a) (q : Q a) (_bad : P b) : P a ∧ Q a := by
  refuses exact And.intro _bad q
  refuses exact And.intro q p
  refuses exact ⟨_bad,q⟩
  exact And.intro p q

/-- A `have` with a wrong type. -/
example (ok : P a) (_bad : P b) : P a := by
  refuses have _ : P a := _bad
  have _ : P a := ok
  exact ok

/-- A bound variable is a name that exists. -/
example (ok : ∀ n, P n → Q n) (_bad : ∀ n, Q n → P n) : ∀ n, P n → Q n := by
  refuses exact fun n h => _bad n h
  exact fun n h => ok n h

/-- A constant with a field behind it is a name that exists. -/
example (ok : P a) : P a := by
  refuses exact pair.left
  exact ok

/-- Another reason, with its words. -/
example (c : Pair) (_old : Nat) : Pair := by
  refuses "is not a field of structure" exact { c with middle := _old }
  exact { c with right := c.right }

/-- A tactic other than `exact`. Mathlib's linter for tactics without effect is on in this file. It must not warn about `refuses`
or about the tactic inside it, here and above. -/
example (_h : a = b) (ok : P b) : P b := by
  refuses "Did not find an occurrence of the pattern" rw [_h]
  exact ok

/-! ## Reported -/

/-- error: refuses: Lean accepts this:
  exact ok
-/
#guard_msgs (substring := true) in
example (ok : P a) : P a := by
  refuses exact ok
  exact ok

/-- error: refuses: the refused term has a name that does not exist: [_bda] -/
#guard_msgs (substring := true) in
/-- A misspelled variable. -/
example (ok : P a) (_bad : P b) : P a := by
  refuses exact _bda
  exact ok

/-- error: refuses: the refused term has a name that does not exist: [And.intor] -/
#guard_msgs (substring := true) in
/-- A misspelled constant. -/
example (p : P a) (q : Q a) (_bad : P b) : P a ∧ Q a := by
  refuses exact And.intor _bad q
  exact And.intro p q

/-- error: refuses: the refused term has a name that does not exist: [qq] -/
#guard_msgs (substring := true) in
/-- A misspelled variable behind a wrong argument. -/
example (p : P a) (q : Q a) (_bad : P b) : P a ∧ Q a := by
  refuses exact And.intro _bad qq
  exact And.intro p q

/-- error: refuses: the refused term has a name that does not exist: [_odl] -/
#guard_msgs (substring := true) in
/-- A misspelled variable that Lean does not reach, because the field is unknown. -/
example (c : Pair) (_old : Nat) : Pair := by
  refuses "is not a field of structure" exact { c with middle := _odl }
  exact c

/-- error: refuses: the refused term has a name that does not exist: [And.intor] -/
#guard_msgs (substring := true) in
/-- A misspelled constant that Lean does not reach. -/
example (c : Pair) : Pair := by
  refuses "is not a field of structure" exact { c with middle := And.intor }
  exact c

/-- error: refuses: Lean stops for another reason:
Invalid field `lefft`
-/
#guard_msgs (substring := true) in
/-- A misspelled field. -/
example (h : P a ∧ Q a) : P a := by
  refuses exact h.lefft
  exact h.left

/-- error: refuses: Lean stops for another reason:
Invalid field `rigth`
-/
#guard_msgs (substring := true) in
/-- A misspelled field behind a wrong argument. Only the second run of the tactic sees it. -/
example (h : P a ∧ Q a) (_bad : P b) : P a ∧ Q a := by
  refuses exact And.intro _bad h.rigth
  exact h

/-- error: refuses: Lean stops for another reason:
Insufficient number of fields
-/
#guard_msgs (substring := true) in
/-- An error that has nothing to do with the type of a term. -/
example (p : P a) (q : Q a) : P a ∧ Q a := by
  refuses exact ⟨p⟩
  exact ⟨p,q⟩

/-- error: refuses: Lean stops for another reason:
Type mismatch
-/
#guard_msgs (substring := true) in
/-- The words belong to another error. -/
example (ok : P a) (_bad : P b) : P a := by
  refuses "is not a field of structure" exact _bad
  exact ok

/-- error: refuses: these words say too little about the error -/
#guard_msgs (substring := true) in
example (ok : P a) (_bad : P b) : P a := by
  refuses "mismatch" exact _bad
  exact ok

/-- error: (deterministic) timeout -/
#guard_msgs (substring := true) in
/-- A limit of time. -/
example (ok : P a) : P a := by
  refuses run_tac (Lean.Core.throwMaxHeartbeat `refuses `maxHeartbeats 1000 : Lean.Elab.Tactic.TacticM Unit)
  exact ok

/-- error: maximum recursion depth has been reached -/
#guard_msgs (substring := true) in
/-- A limit of depth. -/
example (ok : P a) : P a := by
  refuses run_tac (Lean.throwMaxRecDepthAt .missing : Lean.Elab.Tactic.TacticM Unit)
  exact ok

end Growth1324.Tests

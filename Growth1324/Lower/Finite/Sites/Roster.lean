module

public import Growth1324.Lower.Finite.Prefixes.Assignment

/-! # Constructing the assignment from a finite list

The list contains only accepted payments. Agreement is checked on
profile codes, so two entries cannot give the same profile different
representatives. Unlisted profiles of length at least two use the extension rule. Shorter ones use the seed.
-/
@[expose] public section
namespace Domino.Motif
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {κ : Type} {B : Prices κ} {m : Menu}

structure Roster (m : Menu) (B : Prices κ) where
  seed : κ
  empty : B.code seed = []
  pos : 0 < B.budget seed
  entries : List (Forest × κ)
  valid : ∀ a ∈ entries,
    a.1 ∈ m.labels ∧ a.1 ≠ .nil ∧ B.Assigned (Context.code a.1) a.2 ∧
    (Context.code a.1 = [1] → 0 < B.budget a.2)
  agree : ∀ a ∈ entries, ∀ b ∈ entries, Context.code a.1 = Context.code b.1 → a.2 = b.2

namespace Roster
variable (R : Roster m B)

def pick (p : Code) := (R.entries.find? (fun a ↦ Context.code a.1 == p)).map Prod.snd

theorem pick_iff {p : Code} {i : κ} :
    R.pick p = some i ↔ ∃ a ∈ R.entries, Context.code a.1 = p ∧ a.2 = i := by
  unfold pick
  cases e : R.entries.find? (fun a ↦ Context.code a.1 == p) with
  | none =>
    constructor
    · simp
    rintro ⟨a,ha,eq,_⟩
    exact False.elim (List.find?_eq_none.mp e a ha (by simp [eq]))
  | some a =>
    have ha := List.mem_of_find?_eq_some e
    have eq : Context.code a.1 = p := by simpa using List.find?_some e
    simp only [Option.map_some,Option.some.injEq]
    refine ⟨fun h ↦ ⟨a,ha,eq,h⟩,?_⟩
    rintro ⟨b,hb,h,rfl⟩
    exact R.agree _ ha _ hb (eq.trans h.symm)

def assignment : Assignment m B where
  seed := R.seed
  empty := R.empty
  pos := R.pos
  pick := R.pick
  valid h := by
    obtain ⟨a,ha,rfl,rfl⟩ := R.pick_iff.mp h
    obtain ⟨mem,ne,pay,_⟩ := R.valid _ ha
    exact ⟨pay,a.1,mem,ne,rfl⟩
  live h := by
    obtain ⟨a,ha,eq,rfl⟩ := R.pick_iff.mp h
    exact (R.valid _ ha).2.2.2 eq

theorem pays (a : Forest × κ) (ha : a ∈ R.entries) (z d : ℝ) :
    R.assignment.table z d (Context.code a.1) = B.atom a.2 := by
  have pick : R.assignment.pick (Context.code a.1) = some a.2 :=
    R.pick_iff.mpr ⟨a,ha,rfl,rfl⟩
  rw [Assignment.equation,Assignment.update,pick]

theorem extends_unlisted {p : Code} (len : 1 < p.length)
    (absent : ∀ a ∈ R.entries, Context.code a.1 ≠ p) (z d : ℝ) :
    R.assignment.table z d p = Prices.step z d p (R.assignment.table z d) := by
  apply R.assignment.unpaid _ _ _ len
  change R.pick p = none
  simp [pick]
  exact fun a b h ↦ absent (a,b) h

end Roster
end
end Domino.Motif

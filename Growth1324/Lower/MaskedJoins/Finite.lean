module

public import Growth1324.Lower.MaskedJoins.Entry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Finite sums over distinct child shuffles and first-close branches.
Weights can later be instantiated separately for each transition entry. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps Finset
noncomputable section
open scoped Classical

variable {F I D G : Forest} {s u : Bits} {e : Nat} {R : Type*} [AddCommMonoid R]

def childShuffles (I : Forest) (e : Nat) : Finset (Forest × Bits) :=
  univ.image (emit (I := I) (e := e))

theorem mem_childShuffles (ne : I ≠ []) (pos : 0 < e) :
    (D,u) ∈ childShuffles I e ↔
      u[0]? = some false ∧ Legal I D u ∧ Required I e (xMask false u) ∧
      yMask u = List.replicate (size D) true := by
  rw [childShuffles, mem_image]
  constructor
  · rintro ⟨⟨⟨b, len⟩, ⟨E, c⟩⟩, _, h⟩
    change Eligible I e b E at c
    change (E, spell b) = (D, u) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨req, leg⟩ := eligible_iff.mp c
    have first := required_first req ne pos
    refine ⟨?_, leg, by rwa [x_empty], ?_⟩
    · cases b with
      | nil => contradiction
      | cons x b => cases x <;> first | rfl | simp at first
    · simpa [yMask, c.2.1] using y_spell b []
  · rintro ⟨_, h, req, y⟩
    have j := join_iff.mpr h.1
    rw [← j.2] at y
    obtain ⟨b, rfl⟩ := spell_of_y y
    rw [x_empty] at req
    have c := eligible_iff.mpr ⟨req, h⟩
    exact ⟨⟨⟨b, c.1⟩, ⟨D, c⟩⟩, mem_univ _, rfl⟩

theorem C_eq_sum (I : Forest) (e : Nat) (weight : Forest → R) :
    C I e weight = ∑ x ∈ childShuffles I e, weight x.1 := by
  unfold childShuffles
  rw [sum_image emit_injective.injOn]
  rfl

/-- One choice of the active split, the mask and the entire continuation.
No input shuffle is supplied. -/
structure Branch (F D G : Forest) (e : Nat) where
  front : Forest
  back : Forest
  mask : Bits
  rest : Bits
  split : F = front ++ back
  choice : Eligible front (quota front e) mask D
  tail : Local back G (e-front.length) true rest

def Branch.word (p : Branch F D G e) := spell p.mask ++ false :: p.rest

def Branch.part (p : Branch F D G e) : Part F D G e p.word :=
  ⟨p.front, p.back, p.mask, p.rest, p.split, rfl, p.choice, p.tail⟩

def Part.branch (p : Part F D G e s) : Branch F D G e :=
  ⟨p.front, p.back, p.mask, p.rest, p.split, p.choice, p.tail⟩

theorem word_injective : Function.Injective (Branch.word (F := F) (D := D) (G := G) (e := e)) := by
  intro p r eq
  have g : ∀ (v : Bits) (t : Part F D G e v), t.branch = p → v = r.word → p = r := by
    rintro _ t h rfl
    rw [← h, part_unique t r.part]
    rfl
  exact g _ p.part rfl eq

def branchCode (p : Branch F D G e) :
    List.Vector Bool (size F + size (node D :: G)) :=
  ⟨p.word, by
    have j := join_iff.mpr (p.part.reassemble false).2.1.1
    have h := Growth1324.Forest.Cuts.binary_length p.word
    rw [j.1, j.2] at h
    omega⟩

instance branchFintype : Fintype (Branch F D G e) :=
  Fintype.ofInjective branchCode fun _ _ h => word_injective (congrArg Subtype.val h)

def firstWords (F D G : Forest) (e : Nat) : Finset Bits :=
  univ.image (Branch.word (F := F) (D := D) (G := G) (e := e))

theorem mem_firstWords (prev : Bool) :
    s ∈ firstWords F D G e ↔ s[0]? = some false ∧ Local F (node D :: G) e prev s := by
  rw [firstWords, mem_image]
  constructor
  · rintro ⟨p, _, rfl⟩
    exact p.part.reassemble prev
  · rintro ⟨st, h⟩
    obtain ⟨p⟩ := partition st h
    exact ⟨p.branch, mem_univ _, p.word.symm⟩

theorem first_sum (F D G : Forest) (e : Nat) (weight : Bits → R) :
    (∑ s ∈ firstWords F D G e, weight s) = ∑ p : Branch F D G e, weight p.word := by
  unfold firstWords
  rw [sum_image word_injective.injOn]

theorem Branch.nonempty_choice (p : Branch F D G e) (h : p.front ≠ []) :
    1 ≤ quota p.front e ∧ quota p.front e ≤ p.front.length ∧
    (D,spell p.mask) ∈ childShuffles p.front (quota p.front e) := by
  have pos := List.length_pos_of_ne_nil h
  refine ⟨by unfold quota; omega, min_le_right _ _, ?_⟩
  exact mem_image.mpr ⟨⟨⟨p.mask, p.choice.1⟩, ⟨D, p.choice⟩⟩, mem_univ _, rfl⟩

end
end Growth1324.Lower.MaskedJoins

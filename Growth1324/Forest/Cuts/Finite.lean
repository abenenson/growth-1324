module

public import Growth1324.Forest.Cuts.Edge
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! The finite set lives on the original numbered tracks. No balance,
extension or occurrence assumption enters membership. -/
namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {D t : Nat} {T : Tracks D}

def raw (T : Tracks D) (i : Nat) : Bits :=
  if h : i < 2*D-1 then T ⟨i,h⟩ else []

theorem raw_eq (T : Tracks D) (i : Nat) (h : i < 2*D-1) : raw T i = T ⟨i,h⟩ := by
  simp [raw, h]

def mass (T : Tracks D) : Nat := ∑ i : Fin D, (raw T (2*i.val)).length

def Allowed (t : Nat) (T : Tracks D) : Prop :=
  mass T = t ∧ ∀ i, i+1 < D →
    PartialTest ⟨raw T (2*i), raw T (2*i+2), raw T (2*i+1)⟩

theorem cell_bound (h : mass T = t) (i : Nat) (hi : i < D) :
    (raw T (2*i)).length ≤ t := by
  rw [← h, mass]
  exact Finset.single_le_sum (f := fun j : Fin D => (raw T (2*j.val)).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,hi⟩ : Fin D))

theorem tracks_cases (k : Fin (2*D-1)) :
    (∃ i, i < D ∧ k.val = 2*i) ∨ (∃ i, i+1 < D ∧ k.val = 2*i+1) := by
  by_cases a : k.val % 2 = 0
  · exact Or.inl ⟨k.val/2, by omega, by omega⟩
  · exact Or.inr ⟨k.val/2, by omega, by omega⟩

theorem Allowed.bound (h : Allowed t T) (k : Fin (2*D-1)) : (T k).length ≤ 2*t := by
  rw [← raw_eq T k.val k.isLt]
  rcases tracks_cases k with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
  · rw [e]
    have := cell_bound h.1 i hi
    omega
  · have a := cell_bound h.1 i (by omega)
    have b := cell_bound h.1 (i+1) hi
    rw [Nat.mul_add, Nat.mul_one] at b
    obtain ⟨c,d⟩ := (h.2 i hi).1
    change (raw T (2*i)).count true = (raw T (2*i+1)).count true at c
    change (raw T (2*i+2)).count false = (raw T (2*i+1)).count false at d
    rw [e, binary_length, ← c, ← d]
    rw [binary_length] at a b
    omega

def shortWords (n : Nat) : Finset Bits :=
  (Finset.range (n+1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

theorem mem_shortWords {w : Bits} (h : w.length ≤ t) : w ∈ shortWords t := by
  apply Finset.mem_biUnion.mpr
  exact ⟨w.length, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩⟩

noncomputable def B (D t : Nat) : Finset (Tracks D) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (2*D-1) => shortWords (2*t)).filter (Allowed t)

theorem mem_B : T ∈ B D t ↔ mass T = t ∧ ∀ i, i+1 < D →
    PartialTest ⟨raw T (2*i), raw T (2*i+2), raw T (2*i+1)⟩ := by
  classical
  rw [B, Finset.mem_filter]
  exact ⟨And.right, fun h =>
    ⟨Fintype.mem_piFinset.mpr fun k => mem_shortWords (Allowed.bound h k), h⟩⟩

theorem B_finite (D t : Nat) : (B D t : Set (Tracks D)).Finite := Finset.finite_toSet _

theorem no_left (z : Triple) (h : Bundle.Agree z) (e : z.first.count true = 0) :
    PartialTest z := by
  refine ⟨h, ?_⟩
  rintro _ _ _ _ _ ⟨k, _, hk⟩
  have a : k < z.first.count true := rank_lt hk
  omega

theorem no_right (z : Triple) (h : Bundle.Agree z) (e : z.second.count false = 0) :
    PartialTest z := by
  refine ⟨h, ?_⟩
  rintro _ _ _ _ _ _ ⟨k, _, hk⟩
  have a : k < z.second.count false := rank_lt hk
  omega

theorem B_nonempty (hd : 1 ≤ D) (t : Nat) : (B D t).Nonempty := by
  let T : Tracks D := fun k => if k.val = 0 then List.replicate t false else []
  refine ⟨T, mem_B.mpr ⟨?_, ?_⟩⟩
  · rw [mass, Finset.sum_eq_single (⟨0,hd⟩ : Fin D)]
    · simp [raw, T, show 0 < 2*D-1 by omega]
    · intro i _ ne
      have e : i.val ≠ 0 := fun h => ne (Fin.ext h)
      rw [raw_eq T _ (by omega)]
      simp [T, show 2*i.val ≠ 0 by omega]
    · simp
  · intro i hi
    rw [raw_eq T (2*i) (by omega), raw_eq T (2*i+2) (by omega), raw_eq T (2*i+1) (by omega)]
    apply no_left
    all_goals
      simp [Bundle.Agree, T]
      split <;> simp [List.count_replicate]

theorem B_zero (D : Nat) : B D 0 = {fun _ => []} := by
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro h
    funext k
    have a := Allowed.bound (mem_B.mp h) k
    simpa using a
  · rintro rfl
    have e (i : Nat) : raw (D := D) (fun _ => []) i = [] := by simp [raw]
    exact mem_B.mpr ⟨by simp [mass, e], fun i _ => by simp only [e]; exact no_left _ ⟨rfl,rfl⟩ rfl⟩

theorem mem_B_one {T : Tracks 1} : T ∈ B 1 t ↔ (T ⟨0, by decide⟩).length = t := by
  rw [mem_B]
  have h : mass T = (T ⟨0, by decide⟩).length := by
    rw [mass, Finset.sum_eq_single (0 : Fin 1)]
    · exact congrArg List.length (raw_eq T 0 (by decide))
    · intro i _ ne
      exact (ne (Subsingleton.elim _ _)).elim
    · simp
  rw [h]
  exact ⟨And.left, fun e => ⟨e, fun _ h => by omega⟩⟩

theorem B_one_card (t : Nat) : (B 1 t).card = 2^t := by
  let f : (Fin t → Bool) → Tracks 1 := fun g _ => List.ofFn g
  have inj : Function.Injective f := by
    intro g h eq
    exact List.ofFn_injective (congrFun eq ⟨0,by decide⟩)
  have e : B 1 t = Finset.univ.image f := by
    ext T
    rw [mem_B_one, Finset.mem_image]
    constructor
    · intro len
      generalize ht : T ⟨0,by decide⟩ = w at len
      subst t
      refine ⟨w.get, Finset.mem_univ _, ?_⟩
      funext k
      have e : k = ⟨0,by decide⟩ := Fin.ext (by omega)
      rw [e, ht]
      exact List.ofFn_get w
    · rintro ⟨g, _, rfl⟩
      exact List.length_ofFn
  rw [e, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_pi_const]
  simp

end Growth1324.Forest.Cuts

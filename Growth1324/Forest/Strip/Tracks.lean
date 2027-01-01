module

public import Growth1324.Forest.Plot
public import Growth1324.Forest.Bundle

@[expose] public section

/-! Partial traces on a strip. The enumeration is only used for finiteness.
The membership theorem has no realization or balance premise. -/

namespace Growth1324.Forest.Strip
open Trace Plot

abbrev Streams := ℕ → Bits

variable {D t : ℕ}

def cells (x : Tracks D) : Streams := fun i => readEdge x (2*i)
def joins (x : Tracks D) : Streams := fun i => readEdge x (2*i+1)

def weave (D : ℕ) (u v : Streams) : Tracks D := fun i =>
  if i.val % 2 = 0 then u (i.val / 2) else v (i.val / 2)

theorem cells_at (x : Tracks D) (i : ℕ) (h : i < D) :
    cells x i = x ⟨2*i, by omega⟩ := read_lt x ⟨_, by omega⟩

theorem joins_at (x : Tracks D) (i : ℕ) (h : i+1 < D) :
    joins x i = x ⟨2*i+1, by omega⟩ := read_lt x ⟨_, by omega⟩

theorem cells_weave (u v : Streams) {i : ℕ} (h : i < D) :
    cells (weave D u v) i = u i := by
  rw [cells_at _ _ h]
  simp [weave]

theorem joins_weave (u v : Streams) {i : ℕ} (h : i+1 < D) :
    joins (weave D u v) i = v i := by
  rw [joins_at _ _ h]
  simp [weave, show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]

theorem tracks_ext {x y : Tracks D} (hu : ∀ i < D, cells x i = cells y i)
    (hv : ∀ i, i+1 < D → joins x i = joins y i) : x = y := by
  funext ⟨j,hj⟩
  by_cases e : j % 2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
    exact (cells_at x i (by omega)).symm.trans ((hu i (by omega)).trans (cells_at y i (by omega)))
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
    exact (joins_at x i (by omega)).symm.trans ((hv i (by omega)).trans (joins_at y i (by omega)))

def size (D : ℕ) (u : Streams) := ∑ i ∈ Finset.range D, (u i).length

def triple (u v : Streams) (i : ℕ) : Bundle.Triple := ⟨u i, u (i+1), v i⟩

def Tests (D : ℕ) (u v : Streams) : Prop :=
  ∀ i, i+1 < D → Bundle.PartialTest (triple u v i)

theorem tests_agree {x : Tracks D} (h : Tests D (cells x) (joins x)) : Agree x := by
  rintro ⟨k,hk⟩ ⟨j,hj⟩ e
  change k + 1 = j at e
  subst j
  by_cases a : k % 2 = 0
  · obtain ⟨i,rfl⟩ : ∃ i, k = 2*i := ⟨k/2, by omega⟩
    have z : (cells x i).count true = (joins x i).count true := (h i (by omega)).1.1
    rw [cells_at _ _ (by omega), joins_at _ _ (by omega)] at z
    simpa only [(cell_signs i).2] using z
  · obtain ⟨i,rfl⟩ : ∃ i, k = 2*i+1 := ⟨k/2, by omega⟩
    have z : (joins x i).count false = (cells x (i+1)).count false := (h i (by omega)).1.2.symm
    rw [cells_at _ _ (by omega), joins_at _ _ (by omega)] at z
    have s : sign (2*i+1+1) = false := by rw [sign_next, (cell_signs i).2]; rfl
    simp only [s]
    exact z

theorem size_project {w : Word} (h : Bounded (2*D) w) :
    size D (cells (project D w)) = w.length := by
  have eq (v : Word) : size D (cells (project D v)) =
      ∑ i ∈ Finset.range D, (edge (2*i) v).length := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [cells_at _ _ (Finset.mem_range.mp hi)]
    rfl
  rw [eq]
  induction w with
  | nil => simp [edge]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := bounded_cons.mp h
    have step (i : ℕ) : (edge (2*i) (a::w)).length =
        (edge (2*i) w).length + if a/2 = i then 1 else 0 := by
      have e : Touch (2*i) a ↔ a/2 = i := by unfold Touch; omega
      by_cases b : a/2 = i <;> simp [edge, e, b]
    simp only [step, Finset.sum_add_distrib, ih hw, List.length_cons]
    simp [show a/2 < D by omega]

open scoped Classical
noncomputable def B (D t : ℕ) : Finset (Tracks D) :=
  (traces D t).toFinset.filter (fun x => Tests D (cells x) (joins x))

theorem mem_B {x : Tracks D} :
    x ∈ B D t ↔ size D (cells x) = t ∧ Tests D (cells x) (joins x) := by
  rw [B, Finset.mem_filter, List.mem_toFinset, mem_traces]
  constructor
  · rintro ⟨⟨w, ⟨b,rfl⟩,rfl⟩,h⟩
    exact ⟨size_project b,h⟩
  · rintro ⟨s,h⟩
    obtain ⟨w,b,rfl⟩ := (realization_iff x).mpr (tests_agree h)
    exact ⟨⟨w, ⟨b,rfl⟩, (size_project b).symm.trans s⟩,h⟩

theorem mem_B_one {x : Tracks 1} :
    x ∈ B 1 t ↔ (x ⟨0, by decide⟩).length = t := by
  rw [mem_B]
  simp [size, Tests, cells, readEdge]

theorem B_zero (D : ℕ) : B D 0 = {fun _ => []} := by
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨w,⟨_,rfl⟩,len⟩ := mem_traces.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl
  · rintro rfl
    rw [mem_B]
    have e (i : ℕ) : readEdge (h := D) (fun _ => []) i = [] := by
      unfold readEdge
      split <;> rfl
    refine ⟨by simp [size, cells, e], fun i _ => ?_⟩
    simp only [triple, cells, joins, e]
    exact (show Bundle.Nonreject [] by simp [Bundle.Nonreject]).partialTest

end Growth1324.Forest.Strip

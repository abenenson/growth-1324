module

public import Growth1324.Forest.Cuts.Classes

@[expose] public section

/-! The input cells are numbered from one. A path stores exactly one pair
(Pᵢ,Wᵢ) per edge. Its terminal vertex is empty by definition. -/
namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {D t i : Nat} {T U : Tracks D} {s : Profile D}

def cell (T : Tracks D) : Nat → Bits
  | 0 => []
  | j+1 => raw T (2*j)

@[simp] theorem cell_end (T : Tracks D) : cell T (D+1) = [] := by
  simp [cell, raw, show ¬ 2*D < 2*D-1 by omega]

def pad (s : Profile D) : Nat → Counts
  | 0 => ⟨0,0,0⟩
  | j+1 => if h : j < D then s ⟨j,h⟩ else ⟨0,0,0⟩

@[simp] theorem pad_end (s : Profile D) : pad s (D+1) = ⟨0,0,0⟩ := by simp [pad]

theorem cell_counts (h : profile T = s) (i : Nat) : counts (cell T i) = pad s i := by
  subst s
  cases i with
  | zero => rfl
  | succ i =>
    by_cases a : i < D
    · simp [cell, pad, profile, a]
    · simp [cell, pad, raw, a, show ¬ 2*i < 2*D-1 by omega]

def seam (T : Tracks D) : Nat → Bits
  | 0 => List.replicate ((cell T 1).count false) false
  | j+1 => if j+1 < D then raw T (2*j+1)
    else List.replicate ((cell T (j+1)).count true) true

def source (T : Tracks D) (i : Nat) : Triple := ⟨cell T i, cell T (i+1), seam T i⟩

theorem source_ok (h : T ∈ B D t) (hi : i ≤ D) : PartialTest (source T i) := by
  cases i with
  | zero =>
    apply no_left
    · simp [Bundle.Agree, source, cell, seam, List.count_replicate]
    · rfl
  | succ j =>
    by_cases a : j+1 < D
    · simpa [source, cell, seam, a, Nat.mul_add] using (mem_B.mp h).2 j a
    · have b : cell T (j+1+1) = [] := by rw [show j+1 = D by omega, cell_end]
      apply no_right
      · simp [Bundle.Agree, source, seam, a, b, List.count_replicate]
      · simp [source, b]

abbrev Path (D : Nat) := Fin (D+1) → Bits × Bits
variable {y : Path D}

def P (y : Path D) (i : Nat) : Bits := if h : i ≤ D then (y ⟨i,Nat.lt_succ_of_le h⟩).1 else []
def W (y : Path D) (i : Nat) : Bits := if h : i ≤ D then (y ⟨i,Nat.lt_succ_of_le h⟩).2 else []
def triple (y : Path D) (i : Nat) : Triple := ⟨P y i, P y (i+1), W y i⟩

@[simp] theorem P_end (y : Path D) : P y (D+1) = [] := by simp [P]

def Encodes (T : Tracks D) (y : Path D) : Prop :=
  ∀ i ≤ D, Step (source T i) (P y i) (W y i)

theorem path_exists (h : T ∈ B D t) : ∃ y, Encodes T y := by
  have aux (i : Fin (D+1)) : ∃ a : Bits × Bits, Step (source T i.val) a.1 a.2 := by
    obtain ⟨p,w,g⟩ := step_exists (source_ok h (Nat.le_of_lt_succ i.isLt))
    exact ⟨(p,w), g⟩
  refine ⟨fun i => (aux i).choose, ?_⟩
  intro i hi
  simpa only [P, W, dite_eq_left hi] using (aux ⟨i,Nat.lt_succ_of_le hi⟩).choose_spec

theorem Encodes.right (h : Encodes T y) (hi : i ≤ D) :
    marks false (P y (i+1)) = clean (marks false (cell T (i+1))) := by
  by_cases a : i+1 ≤ D
  · exact (h _ a).closes
  · rw [show i = D by omega, P_end, cell_end]
    rfl

theorem Encodes.test (h : Encodes T y) (hi : i ≤ D) : PartialTest (triple y i) :=
  (h i hi).test (h.right hi)

theorem Encodes.unique (h : Encodes T y) (g : Encodes U y) (a : profile T = profile U) :
    T = U := by
  have edge (i : Nat) (hi : i ≤ D) :
      seam T i = seam U i ∧ marks true (cell T i) = marks true (cell U i) ∧
        marks false (cell T (i+1)) = marks false (cell U (i+1)) := by
    apply (h i hi).recover (g i hi)
    · exact congrArg Counts.c ((cell_counts a (i+1)).trans (cell_counts (T := U) rfl (i+1)).symm)
    · exact (h.right hi).symm.trans (g.right hi)
  funext k
  rw [← raw_eq T k.val k.isLt, ← raw_eq U k.val k.isLt]
  rcases tracks_cases k with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
  · rw [e]
    exact recover_row (edge (i+1) hi).2.1 (edge i hi.le).2.2
  · rw [e]
    simpa [seam, hi] using (edge (i+1) hi.le).1

noncomputable def encode (T : ↥(fiber t s)) : Path D :=
  (path_exists (mem_fiber.mp T.property).1).choose

theorem encode_spec (T : ↥(fiber t s)) : Encodes T.val (encode T) :=
  (path_exists (mem_fiber.mp T.property).1).choose_spec

theorem encode_injective (t : Nat) (s : Profile D) :
    Function.Injective (encode (t := t) (s := s)) := by
  intro T U e
  have h := encode_spec T
  rw [e] at h
  exact Subtype.ext (h.unique (encode_spec U)
    ((mem_fiber.mp T.property).2.trans (mem_fiber.mp U.property).2.symm))

/-- A total inverse on the image. The membership search needs only the
profile and the path, since the total is the weight of the profile. -/
noncomputable def decode (s : Profile D) (y : Path D) : Tracks D := by
  classical
  exact if h : ∃ T, T ∈ fiber (weight s) s ∧ Encodes T y then h.choose else fun _ => []

/-- For every trace in the fiber of total t and profile s, decoding its path
with the same profile s recovers the original tracks. -/
theorem decode_encode (T : ↥(fiber t s)) : decode s (encode T) = T.val := by
  have h : ∃ U, U ∈ fiber (weight s) s ∧ Encodes U (encode T) :=
    ⟨T.val, by rw [fiber_weight T.property]; exact T.property, encode_spec T⟩
  rw [decode, dite_eq_left h]
  exact h.choose_spec.2.unique (encode_spec T)
    ((mem_fiber.mp h.choose_spec.1).2.trans (mem_fiber.mp T.property).2.symm)

def edges (y : Path D) : Fin (D+1) → Triple := fun i => triple y i.val

theorem edges_injective (D : Nat) : Function.Injective (edges (D := D)) := by
  intro y z h
  funext i
  have e := congrFun h i
  have a := congrArg Triple.first e
  have b := congrArg Triple.shuffle e
  have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  apply Prod.ext
  · simpa [edges, triple, P, hi] using a
  · simpa [edges, triple, W, hi] using b

theorem encode_edges_injective (t : Nat) (s : Profile D) :
    Function.Injective (fun T : ↥(fiber t s) => edges (encode T)) :=
  (edges_injective D).comp (encode_injective t s)

end Growth1324.Forest.Cuts

module

public import Growth1324.Forest.Plot.Greedy

@[expose] public section

/-! Pointwise tests on the actual finite edges. -/

namespace Growth1324.Forest.Plot
open Trace

variable {p : List ℕ} {t : Projection p} {h i m : ℕ}

theorem edge_shift (s : Tracks (h+1)) (i : ℕ) :
    readEdge s (i+2) = readEdge (rest s) i := by
  by_cases e : i < 2*h-1
  · exact (read_rest s ⟨i, e⟩).trans (read_lt (rest s) ⟨i, e⟩).symm
  · simp [readEdge, e, show ¬ i+2 < 2*(h+1)-1 by omega]

theorem agree_shift {s : Tracks (h+1)} (a : Agree s) : Agree (rest s) := by
  intro i j l
  have e := a ⟨i.val+2, by omega⟩ ⟨j.val+2, by omega⟩ (by dsimp; omega)
  change (rest s i).count (sign (j.val+2)) = (rest s j).count (sign (j.val+2)) at e
  rwa [sign_next, sign_next, Bool.not_not] at e

theorem adjacent {s : Tracks (h+1)} (a : Agree s) (l : 0 < h) :
    (readEdge s 1).count true = (readEdge s 0).count true ∧
    (readEdge s 1).count false = (readEdge (rest s) 0).count false := by
  have z : 0 < 2*(h+1)-1 := by omega
  have o : 1 < 2*(h+1)-1 := by omega
  have d : 2 < 2*(h+1)-1 := by omega
  have x := a ⟨0,z⟩ ⟨1,o⟩ rfl
  have y := a ⟨1,o⟩ ⟨2,d⟩ rfl
  rw [show sign (⟨2,d⟩ : Fin (2*(h+1)-1)).val = false from (cell_signs 1).1] at y
  rw [← edge_shift, readEdge, readEdge, readEdge]
  simp only [Nat.zero_add, o, z, d, dite_true]
  exact ⟨x.symm, y⟩

def Cells (p : List ℕ) (t : Projection p) : Prop :=
  ∀ (i m : ℕ), p[i]? = some m → Cell m (readEdge t (2*i))

def Free (p : List ℕ) (t : Projection p) : Prop :=
  ∀ i, i+1 < p.length →
    ¬ Crossing (readEdge t (2*i)) (readEdge t (2*i+1)) (readEdge t (2*i+2))

theorem cells_cons {s : Projection (m :: p)} :
    Cells (m :: p) s ↔ Cell m (readEdge s 0) ∧ Cells p (rest s) := by
  constructor
  · intro a
    refine ⟨a 0 m rfl, fun j n e => ?_⟩
    have d := a (j+1) n (by simpa using e)
    rwa [Nat.mul_succ, edge_shift] at d
  · rintro ⟨a, b⟩ (_ | j) n e
    · simp at e
      subst n
      exact a
    · rw [Nat.mul_succ, edge_shift]
      exact b _ _ (by simpa using e)

theorem free_cons {s : Projection (m :: p)} :
    Free (m :: p) s ↔
      (p ≠ [] → ¬ Crossing (readEdge s 0) (readEdge s 1) (readEdge (rest s) 0)) ∧
      Free p (rest s) := by
  have shift (i : ℕ) :
      Crossing (readEdge s (2*(i+1))) (readEdge s (2*(i+1)+1)) (readEdge s (2*(i+1)+2)) ↔
      Crossing (readEdge (rest s) (2*i)) (readEdge (rest s) (2*i+1))
        (readEdge (rest s) (2*i+2)) := by
    rw [Nat.mul_succ, show 2*i+2+1 = 2*i+1+2 by omega, edge_shift s (2*i),
      edge_shift s (2*i+1), edge_shift s (2*i+2)]
  constructor
  · intro a
    constructor
    · intro ne
      have l := List.length_pos_iff.mpr ne
      rw [← edge_shift]
      exact a 0 (by simp [l])
    · intro i l
      exact fun e => a (i+1) (by simpa using l) ((shift i).mpr e)
  · rintro ⟨a, b⟩ (_ | i) l
    · simp at l
      have ne : p ≠ [] := by intro e; simp [e] at l
      have := a ne
      rw [← edge_shift] at this
      exact this
    · exact fun e => b i (by simpa using l) ((shift i).mp e)

theorem complete_iff : Complete p t ↔ Agree t ∧ Cells p t ∧ Free p t := by
  induction p with
  | nil =>
    exact ⟨fun a => ⟨a.agree, by simp [Cells], by simp [Free]⟩, fun _ => trivial⟩
  | cons m p ih =>
    rw [cells_cons, free_cons]
    constructor
    · intro a
      have d := ih.mp a.2.2.2.2
      refine ⟨a.agree, ⟨a.1, d.2.1⟩, ?_, d.2.2⟩
      intro ne
      simpa [seam, ne] using a.2.2.2.1
    · rintro ⟨e, ⟨c, cs⟩, f, fs⟩
      have tail := ih.mpr ⟨agree_shift e, cs, fs⟩
      refine ⟨c, ?_⟩
      by_cases z : p = []
      · have no : (seam m p t).count false = 0 := by simp [seam, z, List.count_replicate]
        refine ⟨by simp [seam, z], by rw [no, z]; rfl, ?_, tail⟩
        rintro ⟨_, _, _, _, _, _, _, _, _, _, _, o, _⟩
        exact Nat.not_lt_zero _ ((occBound o).1.trans_eq no)
      · obtain ⟨x, y⟩ := adjacent e (List.length_pos_iff.mpr z)
        rw [seam, ite_eq_right z]
        exact ⟨x.trans c.2, y.trans tail.head.count, f z, tail⟩

theorem starts_iff : Starts p t ↔
    ∀ i, i+1 < p.length → (readEdge t (2*i+1))[0]? = some true := by
  induction p with
  | nil => simp [Starts]
  | cons m p ih =>
    rw [Starts, ih]
    constructor
    · rintro ⟨a, b⟩ (_ | i) l
      · exact a (by intro e; simp [e] at l)
      · rw [show 2*(i+1)+1 = 2*i+1+2 by omega, edge_shift]
        exact b i (by simpa using l)
    · intro a
      constructor
      · intro ne
        have := List.length_pos_iff.mpr ne
        exact a 0 (by simp [this])
      · intro i l
        have d := a (i+1) (by simpa using l)
        rwa [show 2*(i+1)+1 = 2*i+1+2 by omega, edge_shift] at d

end Growth1324.Forest.Plot

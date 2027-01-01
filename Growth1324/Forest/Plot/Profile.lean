module

public import Growth1324.Forest.Plot.Crossing

@[expose] public section

/-! Profiles use the exact finite path projections, including at width zero.
The empty word outside the path and the final all-X shuffle are computed,
never stored. Each recursive step exchanges position and downward rank. -/

namespace Growth1324.Forest.Plot
open Trace

abbrev Projection (p : List ℕ) := Tracks p.length

def first : List ℕ → ℕ
  | [] => 0
  | m :: _ => m

def readEdge {h : ℕ} (t : Tracks h) (i : ℕ) : Bits :=
  if e : i < 2*h-1 then t ⟨i, e⟩ else []

def rest {h : ℕ} (t : Tracks (h+1)) : Tracks h :=
  fun i => t ⟨i.val+2, by omega⟩

def push {h : ℕ} (u v : Bits) (t : Tracks h) : Tracks (h+1) :=
  fun i => if i.val = 0 then u else if i.val = 1 then v else readEdge t (i.val-2)

def seam (m : ℕ) (p : List ℕ) (t : Tracks (p.length+1)) : Bits :=
  if p = [] then List.replicate m true else readEdge t 1

def Complete : (p : List ℕ) → Projection p → Prop
  | [], _ => True
  | m :: p, t =>
    Cell m (readEdge t 0) ∧ (seam m p t).count true = m ∧
    (seam m p t).count false = first p ∧
    ¬ Crossing (readEdge t 0) (seam m p t) (readEdge (rest t) 0) ∧ Complete p (rest t)

def Starts : (p : List ℕ) → Projection p → Prop
  | [], _ => True
  | _ :: p, t => (p ≠ [] → (readEdge t 1)[0]? = some true) ∧ Starts p (rest t)

def pad (p : List ℕ) : Bits := List.replicate (p.sum - first p) false

def draw : (p : List ℕ) → Projection p → Graph
  | [], _ => fun _ _ => False
  | m :: p, t => blend m (seam m p t ++ pad p) (walk (readEdge t 0)) (draw p (rest t))

variable {p : List ℕ} {h m n : ℕ} {t : Projection p} {u v : Bits}

theorem first_le (p : List ℕ) : first p ≤ p.sum := by cases p <;> simp [first]

theorem read_lt (t : Tracks h) (i : Fin (2*h-1)) : readEdge t i.val = t i := by
  simp [readEdge, i.isLt]

theorem read_rest (t : Tracks (h+1)) (i : Fin (2*h-1)) :
    readEdge t (i.val+2) = rest t i := by
  simp [readEdge, rest, show i.val+2 < 2*(h+1)-1 by omega]

theorem push_zero (u v : Bits) (t : Tracks h) : readEdge (push u v t) 0 = u := by
  simp [readEdge, push, show 0 < 2*(h+1)-1 by omega]

theorem push_one (u v : Bits) (t : Tracks h) (l : 0 < h) : readEdge (push u v t) 1 = v := by
  simp [readEdge, push, show 1 < 2*(h+1)-1 by omega]

theorem push_rest (u v : Bits) (t : Tracks h) : rest (push u v t) = t := by
  funext i
  simp [rest, push, read_lt]

theorem allTrue (a : v.count true = m) (b : v.count false = 0) :
    v = List.replicate m true := by
  have l := lengths v
  rw [show m = v.length by omega, List.eq_replicate_length]
  intro x hx
  cases x
  · have := List.count_pos_iff.mpr hx
    omega
  · rfl

theorem push_seam (a : v.count true = m) (b : v.count false = first p)
    (u : Bits) (t : Projection p) : seam m p (push u v t) = v := by
  unfold seam
  split
  · subst p
    exact (allTrue a b).symm
  · exact push_one _ _ _ (List.length_pos_iff.mpr (by assumption))

theorem projection_ext {s t : Tracks (p.length+1)}
    (a : readEdge s 0 = readEdge t 0) (b : seam m p s = seam m p t)
    (c : rest s = rest t) : s = t := by
  funext i
  rw [← read_lt s i, ← read_lt t i]
  by_cases z : i.val = 0
  · rwa [z]
  by_cases o : i.val = 1
  · have ne : p ≠ [] := by
      intro e
      have : p.length = 0 := by rw [e]; rfl
      omega
    rw [o]
    simpa [seam, ne] using b
  let j : Fin (2*p.length-1) := ⟨i.val-2, by omega⟩
  have e : i.val = j.val+2 := by dsimp [j]; omega
  rw [e, read_rest, read_rest, c]

theorem Complete.head (a : Complete p t) : Cell (first p) (readEdge t 0) := by
  cases p with
  | nil => simp [readEdge, Cell, Balanced, first]
  | cons m p => exact a.1

theorem Complete.agree (a : Complete p t) : Agree t := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | cons m p ih =>
    obtain ⟨cell, yes, no, _, tail⟩ := a
    intro i j e
    change Fin (2*(p.length+1)-1) at i j
    have il : i.val < 2*(p.length+1)-1 := i.isLt
    have jl : j.val < 2*(p.length+1)-1 := j.isLt
    have plen : (m :: p).length = p.length + 1 := rfl
    rw [← read_lt t i, ← read_lt t j]
    have ne : p ≠ [] := by
      intro d
      have : p.length = 0 := by rw [d]; rfl
      omega
    simp only [seam, ite_eq_right ne] at yes no
    by_cases z : i.val = 0
    · rw [z, show j.val = 1 by omega]
      exact cell.2.trans yes.symm
    by_cases o : i.val = 1
    · let k : Fin (2*p.length-1) := ⟨0, by omega⟩
      rw [o, show j.val = k.val+2 by dsimp [k]; omega, read_rest, ← read_lt (rest t) k]
      rw [show k.val = 0 from rfl, show sign (0+2) = false from (cell_signs 1).1]
      exact no.trans tail.head.count.symm
    let x : Fin (2*p.length-1) := ⟨i.val-2, by omega⟩
    let y : Fin (2*p.length-1) := ⟨j.val-2, by omega⟩
    rw [show i.val = x.val+2 by dsimp [x]; omega, show j.val = y.val+2 by dsimp [y]; omega,
      read_rest, read_rest, show sign (y.val+2) = sign y.val by rw [sign_next, sign_next]; simp]
    exact ih tail x y (by dsimp [x, y]; omega)

theorem pad_yes (p : List ℕ) : (pad p).count true = 0 := by simp [pad, List.count_replicate]

theorem Complete.split {t : Projection (m :: p)} (a : Complete (m :: p) t)
    (s : Square p.sum (draw p (rest t))) :
    Split m p.sum (seam m p t ++ pad p) (walk (readEdge t 0)) (draw p (rest t))
      (draw (m :: p) t) := by
  obtain ⟨cell, yes, no, _, _⟩ := a
  refine ⟨cell.square, s, by rw [List.count_append, pad_yes, yes, Nat.add_zero], ?_, rfl⟩
  rw [List.count_append, no, pad, List.count_replicate_self, Nat.add_sub_of_le (first_le p)]

theorem Complete.spec (a : Complete p t) :
    Square p.sum (draw p t) ∧ Safe (draw p t) ∧ Front (first p) (readEdge t 0) (draw p t) := by
  induction p with
  | nil =>
    have s : Square 0 (draw [] t) := by
      constructor <;> simp [draw]
    have l : Cell 0 (readEdge t 0) := a.head
    refine ⟨s, by simp [Safe, draw], 0, [], draw [] t, l.square, s, rfl, rfl, ?_⟩
    funext x y
    apply propext
    constructor
    · exact False.elim
    · rintro (⟨_, o, _⟩ | ⟨_, _, o, _, _⟩) <;> exact Nat.not_lt_zero _ (occBound o).2
  | cons m p ih =>
    obtain ⟨s, safe, f⟩ := ih a.2.2.2.2
    have d := a.split s
    rw [List.sum_cons]
    exact ⟨d.square, safeBlend d f a.2.2.1 (pad_yes p) safe a.2.2.2.1, _, _, _, d⟩

theorem Complete.injective {s : Projection p} (a : Complete p t) (b : Complete p s)
    (e : draw p t = draw p s) : t = s := by
  induction p with
  | nil => funext i; exact Fin.elim0 i
  | cons m p ih =>
    have atail := a.2.2.2.2
    have btail := b.2.2.2.2
    have d := a.split atail.spec.1
    rw [e] at d
    obtain ⟨v, u, l⟩ := d.unique (b.split btail.spec.1)
    exact projection_ext (a.1.injective b.1 u) (List.append_cancel_right v)
      (ih atail btail l)

end Growth1324.Forest.Plot

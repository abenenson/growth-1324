module

public import Growth1324.Forest.Strip.Fold

@[expose] public section

/-! # Uniqueness of decoding for greedy staircase words -/

namespace Growth1324.Forest.Strip
open Trace Plot

variable {D s n : ℕ} {p q : List ℕ} {x : Projection p} {y : Projection q}

def Ready (w : Bits) := w = [] ∨ ∃ r, w = true::r

theorem starts_J (D s i : ℕ) (a : Starts p x) : Ready (J D s p x i) := by
  induction p generalizing s with
  | nil => exact Or.inl rfl
  | cons m p ih =>
    have h := ih (step D s) a.2
    rw [J]
    by_cases e : i = s
    · rw [ite_eq_left e,emit]
      split
      · exact h
      · by_cases b : p = []
        · rw [seam,ite_eq_left b]
          cases m with
          | zero => exact h
          | succ m => rw [List.replicate_succ,List.cons_append]; exact Or.inr ⟨_,rfl⟩
        · have t := a.1 b
          rw [seam,ite_eq_right b]
          cases g : readEdge x 1 with
          | nil => simp [g] at t
          | cons z l =>
            have : z = true := by simpa [g] using t
            subst z
            exact Or.inr ⟨_,rfl⟩
    · rw [ite_eq_right e]
      exact h

theorem ready_nonempty {u v : Bits} {b : Bool} (h : Ready u)
    (e : u = b :: v) : b = true := by
  rcases h with rfl | ⟨l,rfl⟩
  · contradiction
  · exact (List.cons.inj e).1.symm

theorem split_join {u v l r : Bits} (hl : Ready l) (hr : Ready r)
    (c : u.count true = v.count true) (e : u ++ l = v ++ r) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      obtain rfl := ready_nonempty hl (v := v ++ r) (b := b) e
      simp at c
  | cons b u ih =>
    cases v with
    | nil =>
      obtain rfl := ready_nonempty hr (v := u ++ l) (b := b) e.symm
      simp at c
    | cons d v =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      exact congrArg (List.cons b) (ih (by simpa [List.count_cons] using c) h)

theorem split_cell {u v l r : Bits} (c : u.length = v.length) (e : u ++ l = v ++ r) :
    u = v := by
  have h := congrArg (List.take u.length) e
  rw [List.take_left, c, List.take_left] at h
  exact h

theorem nil_iff_sum (a : ∀ i ∈ p, 0 < i) : p = [] ↔ p.sum = 0 := by
  cases p with
  | nil => simp
  | cons m p =>
    have := a m (by simp)
    constructor
    · intro e; contradiction
    · intro e; rw [List.sum_cons] at e; omega

theorem unpack (hs : s < D) (a : Complete p x) (b : Complete q y)
    (fa : Starts p x) (fb : Starts q y)
    (pa : ∀ i ∈ p, 0 < i) (pb : ∀ i ∈ q, 0 < i) (sum : p.sum = q.sum)
    (f : first p = first q) (u : ∀ i < D, R D s p x i = R D s q y i)
    (v : ∀ i < D, J D s p x i = J D s q y i) :
    p = q ∧ draw p x = draw q y := by
  induction p generalizing q s with
  | nil =>
    obtain rfl := (nil_iff_sum pb).mpr sum.symm
    exact ⟨rfl,rfl⟩
  | cons m p ih =>
    cases q with
    | nil => exact False.elim (List.cons_ne_nil _ _ ((nil_iff_sum pa).mpr sum))
    | cons k q =>
      change m = k at f
      subst k
      rw [List.sum_cons,List.sum_cons] at sum
      have st := Nat.add_left_cancel sum
      have pp := fun i (e : i ∈ p) => pa i (List.mem_cons_of_mem _ e)
      have pq := fun i (e : i ∈ q) => pb i (List.mem_cons_of_mem _ e)
      have nil : p = [] ↔ q = [] := by rw [nil_iff_sum pp,nil_iff_sum pq,st]
      have us := u s hs
      have vs := v s hs
      simp only [R,J,ite_true] at us vs
      have row : readEdge x 0 = readEdge y 0 := by
        apply split_cell _ us
        rw [← lengths, ← lengths (readEdge y 0), a.1.2, a.1.count,b.1.2,b.1.count]
      have j : seam m p x = seam m q y := by
        by_cases e : p = []
        · rw [seam,seam,ite_eq_left e,ite_eq_left (nil.mp e)]
        · have ne := mt nil.mpr e
          simp only [emit, e, ne, and_false, ite_false] at vs
          exact split_join (starts_J D (step D s) s fa.2) (starts_J D (step D s) s fb.2)
            (a.2.1.trans b.2.1.symm) vs
      have je : emit D s m p x = emit D s m q y := by simp only [emit,nil,j]
      have f' : first p = first q := by rw [← a.2.2.1,← b.2.2.1,j]
      have u' : ∀ i < D, R D (step D s) p (rest x) i = R D (step D s) q (rest y) i := by
        intro i hi
        have h := u i hi
        rw [R,R,row] at h
        exact List.append_cancel_left h
      have v' : ∀ i < D, J D (step D s) p (rest x) i = J D (step D s) q (rest y) i := by
        intro i hi
        have h := v i hi
        rw [J,J,je] at h
        exact List.append_cancel_left h
      obtain ⟨eq,d⟩ := ih (step_lt hs) a.2.2.2.2 b.2.2.2.2 fa.2 fb.2 pp pq st f' u' v'
      refine ⟨congrArg (List.cons m) eq,?_⟩
      rw [draw,draw,row,j,d,congrArg pad eq]

def packed (D s : ℕ) (p : List ℕ) (x : Projection p) : Tracks D :=
  weave D (R D s p x) (padded D s p x)

theorem packed_inj {a b : Code n} (hs : s < D) (f : first a.profile = first b.profile)
    (g : packed D s a.profile a.projections = packed D s b.profile b.projections)
    (cut : J D s a.profile a.projections (D-1) = J D s b.profile b.projections (D-1)) : a = b := by
  unfold packed at g
  refine And.elim Code.ext_of_draw (unpack hs a.complete b.complete a.starts b.starts
    a.positive b.positive (a.sum.trans b.sum.symm) f ?_ ?_)
  · intro i hi
    have z := congrArg (fun t : Tracks D => cells t i) g
    simpa only [cells_weave _ _ hi] using z
  · intro i hi
    by_cases e : i+1 < D
    · have z := congrArg (fun t : Tracks D => joins t i) g
      rw [joins_weave _ _ e, joins_weave _ _ e, padded, padded, f] at z
      exact List.append_cancel_left z
    · rw [show i = D-1 by omega]
      exact cut

end Growth1324.Forest.Strip

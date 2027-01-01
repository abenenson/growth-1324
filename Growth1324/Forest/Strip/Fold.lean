module

public import Growth1324.Forest.Strip.Pieces

@[expose] public section

/-! Zero-based cyclic packing. Index D-1 on the join side is the single
saved stream. At an internal boundary the last real cell contributes its
all-X seam. At a cut there is no such terminal seam to store. -/

namespace Growth1324.Forest.Strip
open Trace Plot

variable {D m s i : ℕ} {p : List ℕ} {x : Projection p}

def step (D s : ℕ) := if s+1 < D then s+1 else 0

theorem step_lt (h : s < D) : step D s < D := by unfold step; split <;> omega

def emit (D s m : ℕ) (p : List ℕ) (x : Projection (m::p)) :=
  if s+1 = D ∧ p = [] then [] else seam m p x

def R (D : ℕ) : ℕ → (p : List ℕ) → Projection p → Streams
  | _, [], _, _ => []
  | s, _::p, x, i => (if i = s then readEdge x 0 else []) ++ R D (step D s) p (rest x) i

def J (D : ℕ) : ℕ → (p : List ℕ) → Projection p → Streams
  | _, [], _, _ => []
  | s, m::p, x, i => (if i = s then emit D s m p x else []) ++ J D (step D s) p (rest x) i

def later (D s : ℕ) : (p : List ℕ) → Projection p → Streams
  | [], _, _ => []
  | _::p, x, i => R D (step D s) p (rest x) i

def padded (D s : ℕ) (p : List ℕ) (x : Projection p) : Streams := fun i =>
  (if i+1 = s then List.replicate (first p) false else []) ++ J D s p x i

theorem split_R (D s i : ℕ) (p : List ℕ) (x : Projection p) :
    R D s p x i = (if i = s then readEdge x 0 else []) ++ later D s p x i := by
  cases p with
  | nil => simp [R,later,readEdge]
  | cons => rfl

theorem crossing_transfer {u j v : Bits} (h : ¬ Crossing u j v) :
    ¬ Bundle.Crossing ⟨u,v,j⟩ := by
  rintro ⟨s,t,i,k,st,⟨x,hx,px⟩,⟨y,hy,py⟩,
    ⟨d,l,q,r,td,⟨z,hz,pz⟩,nx⟩,⟨a,b,p,f,as',⟨w,hw,pw⟩,ny⟩⟩
  exact h ⟨a,s,t,d,w,x,y,z,as',st,td,hw,hx,hy,hz,
    ⟨p,k,f,b,ny,pw,py⟩,⟨i,q,l,r,nx,px,pz⟩⟩

theorem folded_pair (a : Complete p x) (hs : s < D) (hi : i+1 < D) :
    Full (R D s p x i) (later D s p x (i+1)) (J D s p x i) := by
  induction p generalizing s with
  | nil => exact full_nil
  | cons m p ih =>
    obtain ⟨c,yes,no,free,tail⟩ := a
    have h := ih tail (step_lt hs)
    rw [R,later,J,split_R D (step D s) (i+1)]
    by_cases e : i = s
    · subst s
      have st : step D i = i+1 := ite_eq_left hi
      rw [ite_eq_left rfl, ite_eq_left st.symm, ite_eq_left rfl, emit,
        ite_eq_right (by omega)]
      exact h.prepend ⟨⟨c.2.trans yes.symm, tail.head.count.trans no.symm⟩,
        c.1,tail.head.1⟩ (crossing_transfer free)
    · have ne : i+1 ≠ step D s := by unfold step; split <;> omega
      simpa only [ite_eq_right e,ite_eq_right ne,List.nil_append] using h

theorem folded_solid (a : Complete p x) (hs : s < D) :
    Solid D (R D s p x) (padded D s p x) := by
  intro i hi
  have h := folded_pair a hs hi
  rw [split_R D s (i+1),padded]
  by_cases e : i+1 = s
  · rw [ite_eq_left e, ite_eq_left e]
    have b : Bundle.Complete ⟨[],readEdge x 0,List.replicate (first p) false⟩ := by
      refine ⟨⟨?_,?_⟩,?_,a.head.1⟩
      · simp [List.count_replicate]
      · simp [a.head.count]
      · simp [Balanced]
    have f : ¬ Crossing [] (List.replicate (first p) false) (readEdge x 0) := by
      rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨l,r,eq,_,_⟩,_⟩
      have m : true ∈ List.replicate (first p) false := by rw [eq]; simp
      simp at m
    exact h.prepend b (crossing_transfer f)
  · simpa only [ite_eq_right e,List.nil_append] using h

theorem folded_size (a : Complete p x) (hs : s < D) :
    size D (R D s p x) = 2*p.sum := by
  induction p generalizing s with
  | nil => simp [size,R]
  | cons m p ih =>
    have hh := ih a.2.2.2.2 (step_lt hs)
    have len := lengths (readEdge x 0)
    rw [a.1.2,a.1.count] at len
    have term (i : ℕ) : (R D s (m::p) x i).length =
        (if s = i then m+m else 0) + (R D (step D s) p (rest x) i).length := by
      by_cases e : s = i
      · subst i
        simp [R,len]
      · simp [R,e,Ne.symm e]
    unfold size at hh ⊢
    simp only [term, Finset.sum_add_distrib, hh,List.sum_cons]
    simp [hs]
    omega

theorem rotate_sum (D : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.range D, f (step D s) = ∑ s ∈ Finset.range D, f s := by
  cases D with
  | zero => rfl
  | succ D =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' f]
    have e : step (D+1) D = 0 := by simp [step]
    rw [e]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [step,ite_eq_left (by omega)]

def cost (D s : ℕ) (p : List ℕ) (x : Projection p) := (J D s p x (D-1)).length

theorem sum_cost (a : Complete p x) (hd : 0 < D) :
    (∑ s ∈ Finset.range D, cost D s p x) + first p ≤ 2*p.sum := by
  induction p with
  | nil => simp [cost,J,first]
  | cons m p ih =>
    have tail := ih a.2.2.2.2
    have l := lengths (seam m p x)
    rw [a.2.1,a.2.2.1] at l
    have term (s : ℕ) : cost D s (m::p) x ≤
        (if D-1 = s then m + first p else 0) + cost D (step D s) p (rest x) := by
      rw [cost,J,List.length_append]
      apply Nat.add_le_add_right
      split
      · unfold emit
        split
        · exact Nat.zero_le _
        · exact l.ge
      · exact le_rfl
    have g := Finset.sum_le_sum (s := Finset.range D) (fun i _ => term i)
    rw [Finset.sum_add_distrib,rotate_sum D (fun j => cost D j p (rest x))] at g
    simp only [Finset.sum_ite_eq,Finset.mem_range,ite_eq_left (show D-1 < D by omega)] at g
    rw [first,List.sum_cons]
    omega

theorem cheap_start (a : Complete p x) (hd : 0 < D) :
    ∃ s : Fin D, cost D s.val p x ≤ 2*p.sum / D := by
  by_contra! bad
  have h := Finset.sum_le_sum (s := Finset.range D)
    (fun i hi => show 2*p.sum / D + 1 ≤ cost D i p x from bad ⟨i,Finset.mem_range.mp hi⟩)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  have u := sum_cost a hd
  have v := (Nat.le_div_iff_mul_le hd).mpr (show (2*p.sum / D + 1)*D ≤ 2*p.sum by
    rw [Nat.mul_comm]; omega)
  omega

end Growth1324.Forest.Strip

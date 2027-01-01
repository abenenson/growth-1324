module

public import Growth1324.Lower.MaskedJoins.Marks

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps BlockRenewal

/-- Active trees must all finish before a cut is available. -/
def ready (A H : Forest) (n : ℕ) := ∃ k, n = size A + k ∧ Boundary H k

def gapsAt (A H G : Forest) := ends (ready A H) (Boundary G)

def Shift (E E' : Ends) (u : Bits) :=
  ∀ b k, E b (u.count b + k) ↔ E' b k

def Clear (E : Ends) (u : Bits) :=
  ∀ j, 0 < j → j < u.length → ¬ both E (u.take j)

def Residual (E : Ends) (v : Bits) :=
  Simple E v ∧ (both E [] → v = [])

variable {A H G I J K D : Forest} {u v : Bits} {E E' : Ends}

theorem ready_nil (H : Forest) : ready [] H = Boundary H := by
  funext n
  simp [ready, show size [] = 0 from rfl]

theorem ready_zero : ready A H 0 ↔ A = [] := by
  constructor
  · rintro ⟨k,h,_⟩
    exact size_zero (by omega)
  · rintro rfl
    rw [ready_nil]
    exact boundary_zero _

theorem shifted (h : Shift E E' u) (v : Bits) : both E (u ++ v) ↔ both E' v := by
  simp only [both, List.count_append, h true, h false]

theorem simple_shift (hu : u ≠ []) (c : Clear E u) (h : Shift E E' u) :
    Simple E (u ++ v) ↔ Residual E' v := by
  constructor
  · intro p
    have aux (t : Bits) (pre : t <+: v) (b : both E' t) : t = v := by
      obtain ⟨w,rfl⟩ := pre
      have g := p (u ++ t) ⟨w, List.append_assoc _ _ _⟩ ((shifted h _).mpr b)
      exact List.append_cancel_left (g.resolve_left (by simp [hu]))
    exact ⟨fun t pre b => .inr (aux t pre b), fun b => (aux [] List.nil_prefix b).symm⟩
  · rintro ⟨p,z⟩ t pre b
    by_cases e : t = []
    · exact .inl e
    right
    have f : (u ++ v).take t.length = t := by
      obtain ⟨w,eq⟩ := pre
      rw [← eq, List.take_left]
    by_cases lt : t.length < u.length
    · have g := c t.length (List.length_pos_of_ne_nil e) lt
      rw [← List.take_append_of_le_length (l₂ := v) lt.le, f] at g
      contradiction
    obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [en, List.take_length_add_append] at f
    rw [← f] at b ⊢
    have a := (shifted h _).mp b
    rcases p _ (List.take_prefix n v) a with eq | eq
    · rw [eq] at a
      rw [eq, z a]
    · rw [eq]

theorem cuts_shift (hu : u ≠ []) (c : Clear E u) (h : Shift E E' u) :
    cuts E (u ++ v) = tick (both E' []) + cuts E' v := by
  have e : both E u ↔ both E' [] := by simpa using shifted h []
  have a : cuts E u = tick (both E' []) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hu).ne'
    unfold cuts tally
    rw [hn, Finset.sum_range_succ]
    have z : (∑ i ∈ Finset.range n, tick (both E (u.take (i+1)))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      simp [tick, c (i+1) (by omega) (by omega)]
    change u.length = n+1 at hn
    rw [z, zero_add, ← hn]
    simp only [List.take_length, e]
  rw [← a, cuts, cuts, cuts, List.length_append]
  apply tally_split
  · intro i hi
    rw [List.take_append_of_le_length hi]
  · intro i
    rw [List.take_length_add_append, shifted h]

theorem x_shift (B : ℕ → Prop) (eq : size A = size I + 1) :
    Shift (ends (ready A H) B) (ends (ready I H) B) [true] := by
  intro b k
  cases b
  · simp [ends]
  · change ready A H (1+k) ↔ ready I H k
    unfold ready
    exact exists_congr fun m => and_congr_left' (by omega)

theorem x_root_shift (B : ℕ → Prop) :
    Shift (ends (ready [] (node A :: H)) B) (ends (ready A H) B) [true] := by
  intro b k
  cases b
  · simp [ends]
  · rw [ready_nil]
    change Boundary (node A :: H) (1+k) ↔ ready A H k
    rw [boundary_cons _ _ (by omega), half_node]
    unfold ready
    exact exists_congr fun m => and_congr_left' (by omega)

theorem y_clear (start : u[0]? = some false) (last : ∃ w, u = w ++ [false])
    (num : u.count false = half (node D)) {B X : ℕ → Prop}
    (sub : ∀ n, B n → Boundary (node D :: G) n) :
    Clear (ends X B) u := by
  intro j pos lt b
  have l := earlier start pos
  change 0 < (u.take j).count false at l
  obtain ⟨k,hk,_⟩ := (boundary_cons (node D) G l).mp (sub _ b.2)
  obtain ⟨w,rfl⟩ := last
  simp only [List.length_append, List.length_singleton] at lt
  rw [List.take_append_of_le_length (by omega : j ≤ w.length)] at hk
  have h := rank_bound w false j
  unfold Growth1324.Forest.Cuts.rank at h
  simp at num
  omega

theorem y_shift (j : Join I [node D] u) {B B' X X' : ℕ → Prop}
    (x : ∀ k, X (size I + k) ↔ X' k)
    (y : ∀ k, B (half (node D) + k) ↔ B' k) :
    Shift (ends X B) (ends X' B') u := by
  intro b k
  cases b
  · simp [ends,j.2,size_cons,show size [] = 0 from rfl,y]
  · simp [ends,j.1,x]

theorem unfinished (I J H : Forest) (k : ℕ) :
    ready (I ++ J) H (size I+k) ↔ ready J H k := by
  simp [ready, size_append, Nat.add_assoc]

theorem finished (A J K : Forest) (k : ℕ) :
    ready A (J ++ K) (size (A ++ J)+k) ↔ ready [] K k := by
  rw [ready_nil, size_append, Nat.add_assoc]
  simp [ready, boundary_tail]

end Growth1324.Lower.MaskedJoins

module
prelude
public import Growth1324.Upper.Keys.Words.Tags

@[expose] public section
namespace Graph

def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total w m + w m

/-- Locate the last block whose start is at most the index. Empty
blocks require no special case, including at the right endpoint. -/
def splitAt (w : Nat → Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | m+1, a => if a < total w m then splitAt w m a else (m,a - total w m)

variable {w : Nat → Nat} {m i j a b x y : Nat}

theorem total_congr {v : Nat → Nat} (e : ∀ i, i < m → w i = v i) :
    total w m = total v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total,total,ih (fun i h => e i (by omega)),e m (by omega)]

theorem block_encode (hi : i < m) (hj : j < w i) :
    total w i + j < total w m ∧ splitAt w m (total w i + j) = (i,j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total,splitAt]
    by_cases e : i = m
    · subst i
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
      exact ⟨by omega,rfl⟩
    · obtain ⟨lt,eq⟩ := ih (by omega)
      rw [ite_eq_left lt]
      exact ⟨by omega,eq⟩

theorem block_decode (h : a < total w m) :
    ∃ i j, splitAt w m a = (i,j) ∧ i < m ∧ j < w i ∧ total w i + j = a := by
  induction m with
  | zero => rw [total] at h; omega
  | succ m ih =>
    rw [total] at h
    rw [splitAt]
    split
    next lt =>
      obtain ⟨i,j,e,hi,hj,ha⟩ := ih lt
      exact ⟨i,j,e,by omega,hj,ha⟩
    next => exact ⟨m,a - total w m,rfl,by omega,by omega,by omega⟩

theorem pair_encode (hx : x < a) (hy : y < b) :
    x*b+y < a*b ∧ (x*b+y)/b = x ∧ (x*b+y)%b = y := by
  have hb : 0 < b := by omega
  have le := Nat.mul_le_mul_right b (show x+1 ≤ a from hx)
  rw [Nat.succ_mul] at le
  refine ⟨by omega,?_,Nat.mul_add_mod_of_lt hy⟩
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hy,Nat.zero_add]

theorem pair_decode (h : i < a*b) :
    i/b < a ∧ i%b < b ∧ i/b*b + i%b = i := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,Nat.mul_zero] at h; omega
  exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr h,Nat.mod_lt _ hb,Nat.div_add_mod' _ _⟩

/-- Structural recursion on the length of a table of small counts.
The entry at m can read any of the earlier entries. -/
def tab (step : Nat → (Nat → Nat) → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, i => if i = m then step m (tab step m) else tab step m i

def value (step : Nat → (Nat → Nat) → Nat) (m : Nat) := step m (tab step m)

theorem tab_get (step : Nat → (Nat → Nat) → Nat) (h : i < m) :
    tab step m i = value step i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tab]
    split
    next e => subst i; rfl
    next => exact ih (by omega)

end Graph

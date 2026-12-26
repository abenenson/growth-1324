module
prelude
public import Init

/-! Balanced routing over literal rows. Depends on Init alone. `Bank.get` and
`Wire.eval` are written with the recursors, as core does for `Lean.RArray.get`, so
the kernel does not unfold a compiled recursion. No width, count or name of a
client occurs here. -/

@[expose] public section
namespace Route

/-! ## Fields of a joined literal -/

/-- Field `i` of `x` at stride `s`. -/
def digit (s x i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mul s i)) (Nat.pow 2 s)

/-- Add `high` shifted left by `dist` bits to `low`. The fields are disjoint when `low < 2^dist`. -/
def splice (dist low high : Nat) : Nat := Nat.add low (Nat.shiftLeft high dist)

theorem digit_eq (s x i : Nat) : digit s x i = x / 2^(s*i) % 2^s := by
  show (x >>> (s*i)) % 2^s = _
  rw [Nat.shiftRight_eq_div_pow]

theorem splice_eq (d x y : Nat) : splice d x y = x + y * 2^d := by
  show x + y <<< d = _
  rw [Nat.shiftLeft_eq]

theorem digit_low {s n i x y : Nat} (hi : i < n) :
    digit s (splice (Nat.mul s n) x y) i = digit s x i := by
  have h : Nat.mul s n = s*(n-1-i) + s + s*i := by
    have e : n = (n-1-i) + 1 + i := by omega
    calc s*n = s*((n-1-i)+1+i) := congrArg (fun k => s*k) e
      _ = _ := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [digit_eq, digit_eq, splice_eq, h, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← Nat.mul_assoc,
    Nat.add_mul_mod_self_right]

theorem digit_high {s n j x y : Nat} (hx : x < 2^(s*n)) :
    digit s (splice (Nat.mul s n) x y) (n+j) = digit s y j := by
  rw [digit_eq, digit_eq, splice_eq, Nat.mul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  show (x + y * 2^(s*n)) / 2^(s*n) / 2^(s*j) % 2^s = _
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem splice_lt {s n m x y : Nat} (hx : x < 2^(s*n)) (hy : y < 2^(s*m)) :
    splice (Nat.mul s n) x y < 2^(s*(n+m)) := by
  rw [splice_eq, Nat.mul_add, Nat.pow_add]
  show x + y * 2^(s*n) < 2^(s*n) * 2^(s*m)
  calc x + y * 2^(s*n) < 2^(s*n) + y * 2^(s*n) := Nat.add_lt_add_right hx _
    _ = (y+1) * 2^(s*n) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2^(s*m) * 2^(s*n) := Nat.mul_le_mul_right _ hy
    _ = _ := Nat.mul_comm _ _

/-! ## Banks -/

/-- A search tree. Keys at or below the pivot are on the left. -/
inductive Bank where
  | slot (key row : Nat)
  | fork (pivot : Nat) (low high : Bank)

namespace Bank

/-- Each leaf checks its key. A mismatched key gives `miss`, and a match gives the row stored at that leaf. -/
noncomputable def get (miss : Nat) (b : Bank) : Nat → Nat :=
  Bank.rec (motive := fun _ => Nat → Nat)
    (fun key row k => Bool.rec (motive := fun _ => Nat) miss row (Nat.beq k key))
    (fun pivot _ _ low high k =>
      Bool.rec (motive := fun _ => Nat) (high k) (low k) (Nat.ble k pivot)) b

variable {miss : Nat}

theorem get_slot (a x k : Nat) : get miss (.slot a x) k = if k = a then x else miss := by
  show Bool.rec (motive := fun _ => Nat) miss x (Nat.beq k a) = _
  cases h : Nat.beq k a with
  | true => exact (ite_eq_left (Nat.eq_of_beq_eq_true h)).symm
  | false =>
    have ne : k ≠ a := by
      intro e
      rw [e, Nat.beq_refl] at h
      cases h
    exact (ite_eq_right ne).symm

theorem get_fork (p : Nat) (l r : Bank) (k : Nat) :
    get miss (.fork p l r) k = if k ≤ p then get miss l k else get miss r k := by
  show Bool.rec (motive := fun _ => Nat) (get miss r k) (get miss l k) (Nat.ble k p) = _
  cases h : Nat.ble k p with
  | true => exact (ite_eq_left (Nat.le_of_ble_eq_true h)).symm
  | false =>
    have ne : ¬ k ≤ p := by
      intro e
      rw [Nat.ble_eq_true_of_le e] at h
      cases h
    exact (ite_eq_right ne).symm

/-- The stored pairs, left to right. -/
def entries : Bank → List (Nat × Nat)
  | .slot a x => [(a,x)]
  | .fork _ l r => l.entries ++ r.entries

/-- Whatever is not a miss is a stored row at exactly the requested key. -/
theorem get_mem (b : Bank) (k : Nat) :
    get miss b k = miss ∨ (k, get miss b k) ∈ b.entries := by
  induction b with
  | slot a x =>
    rw [get_slot, entries]
    split
    · rename_i e
      subst e
      exact .inr (List.mem_singleton.mpr rfl)
    · exact .inl rfl
  | fork p l r hl hr =>
    rw [get_fork, entries]
    split
    · exact hl.imp id fun h => List.mem_append.mpr (.inl h)
    · exact hr.imp id fun h => List.mem_append.mpr (.inr h)

/-- Every row is below the miss value `2^w`. -/
def fits (w : Nat) : Bank → Bool
  | .slot _ x => Nat.blt x (Nat.pow 2 w)
  | .fork _ l r => l.fits w && r.fits w

theorem get_le {w : Nat} {b : Bank} (h : b.fits w = true) (k : Nat) :
    b.get (2^w) k ≤ 2^w := by
  induction b with
  | slot a x =>
    rw [fits, Nat.blt_eq] at h
    rw [get_slot]
    split
    · exact Nat.le_of_lt h
    · exact Nat.le_refl _
  | fork p l r hl hr =>
    rw [fits, Bool.and_eq_true] at h
    rw [get_fork]
    split
    · exact hl h.1
    · exact hr h.2

/-- The keys are exactly `lo, …, hi-1`, each once, with every row below `2^w`.
One traversal. It does not assume where the emitter split the interval. -/
def dense (w : Nat) : Bank → Nat → Nat → Bool
  | .slot a x, lo, hi => Nat.beq a lo && Nat.beq hi (Nat.succ lo) && Nat.blt x (Nat.pow 2 w)
  | .fork p l r, lo, hi => l.dense w lo (Nat.succ p) && r.dense w (Nat.succ p) hi

theorem dense_fork {w p lo hi : Nat} {l r : Bank} (hl : l.dense w lo (p+1) = true)
    (hr : r.dense w (p+1) hi = true) : (Bank.fork p l r).dense w lo hi = true := by
  rw [dense, Bool.and_eq_true]
  exact ⟨hl,hr⟩

/-- A row that is present is distinguishable from a miss. -/
theorem dense_lt {w : Nat} {b : Bank} : ∀ {lo hi : Nat}, b.dense w lo hi = true →
    ∀ k, lo ≤ k → k < hi → b.get (2^w) k < 2^w := by
  induction b with
  | slot a x =>
    intro lo hi h k low high
    rw [dense, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨ha,hh⟩,hx⟩ := h
    have e : k = a := by omega
    rw [get_slot, ite_eq_left e]
    exact hx
  | fork p l r hl hr =>
    intro lo hi h k low high
    rw [dense, Bool.and_eq_true] at h
    rw [get_fork]
    split
    · rename_i le
      exact hl h.1 k low (Nat.lt_succ_of_le le)
    · rename_i nle
      exact hr h.2 k (Nat.lt_of_not_le nle) high

end Bank

/-! ## Ordered references -/

/-- A tree of ordered references. `sized` checks that each stored split equals the length of `low`. -/
inductive Wire where
  | ref (key : Nat)
  | join (size : Nat) (low high : Wire)

namespace Wire

/-- Read every reference through `send` and join the results at one stride. -/
noncomputable def eval (send : Nat → Nat) (stride : Nat) (t : Wire) : Nat :=
  Wire.rec (motive := fun _ => Nat) (fun key => send key)
    (fun size _ _ low high => splice (Nat.mul stride size) low high) t

def size : Wire → Nat
  | .ref _ => 1
  | .join _ l r => l.size + r.size

/-- The stored split sizes are the true ones. -/
def sized : Wire → Bool
  | .ref _ => true
  | .join n l r => Nat.beq n l.size && (l.sized && r.sized)

def keyAt : Wire → Nat → Nat
  | .ref k, _ => k
  | .join n l r, i => if i < n then l.keyAt i else r.keyAt (i-n)

/-- `p` holds at every reference. -/
def all (p : Nat → Bool) : Wire → Bool
  | .ref k => p k
  | .join _ l r => l.all p && r.all p

theorem keyAt_low {n i : Nat} {l r : Wire} (h : i < n) :
    (Wire.join n l r).keyAt i = l.keyAt i := by
  rw [keyAt, ite_eq_left h]

theorem keyAt_high {n i : Nat} {l r : Wire} :
    (Wire.join n l r).keyAt (n+i) = r.keyAt i := by
  rw [keyAt, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

theorem all_at {p : Nat → Bool} {t : Wire} (h : t.all p = true) (i : Nat) :
    p (t.keyAt i) = true := by
  induction t generalizing i with
  | ref k => exact h
  | join n l r hl hr =>
    rw [all, Bool.and_eq_true] at h
    rw [keyAt]
    split
    · exact hl h.1 i
    · exact hr h.2 _

/-- A joined read determines every single read. The bound is needed: without it a carry
can give two different reads the same join. -/
theorem spec {send : Nat → Nat} {s : Nat} (t : Wire) : t.sized = true →
    (∀ i, i < t.size → send (t.keyAt i) < 2^s) →
    t.eval send s < 2^(s*t.size) ∧
      ∀ i, i < t.size → digit s (t.eval send s) i = send (t.keyAt i) := by
  induction t with
  | ref k =>
    intro _ hs
    have h0 : send k < 2^s := hs 0 Nat.one_pos
    refine ⟨?_,fun i hi => ?_⟩
    · show send k < 2^(s*1)
      rw [Nat.mul_one]
      exact h0
    have e : i = 0 := Nat.lt_one_iff.mp hi
    subst e
    show digit s (send k) 0 = send k
    rw [digit_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h0]
  | join n l r hl hr =>
    intro ht hs
    rw [sized, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at ht
    obtain ⟨hn,tl,tr⟩ := ht
    subst hn
    have total : (Wire.join l.size l r).size = l.size + r.size := rfl
    rw [total] at hs ⊢
    have L := hl tl fun i hi => by
      have h := hs i (Nat.lt_of_lt_of_le hi (Nat.le_add_right l.size r.size))
      rwa [keyAt_low hi] at h
    have R := hr tr fun i hi => by
      have h := hs (l.size+i) (Nat.add_lt_add_left hi l.size)
      rwa [keyAt_high] at h
    have whole : (Wire.join l.size l r).eval send s =
        splice (Nat.mul s l.size) (l.eval send s) (r.eval send s) := rfl
    rw [whole]
    refine ⟨splice_lt L.1 R.1,fun i hi => ?_⟩
    by_cases h : i < l.size
    · rw [keyAt_low h, digit_low h]
      exact L.2 i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h)
    rw [keyAt_high, digit_high L.1]
    exact R.2 j (Nat.lt_of_add_lt_add_left hi)

end Wire

/-! ## Delivery

`keys` and `rows` are two literals joined outside. One wire proves both. -/

/-- The bounds hold because the stride leaves room for the miss value. -/
theorem roomy {b : Bank} {t : Wire} {w s : Nat} (h : b.fits w = true) (lt : w < s) :
    ∀ i, i < t.size → b.get (2^w) (t.keyAt i) < 2^s :=
  fun i _ => Nat.lt_of_le_of_lt (Bank.get_le h (t.keyAt i)) (Nat.pow_lt_pow_right (by decide) lt)

/-- Check that all reads are below `2^s`. At `s = w` this excludes the miss value `2^w`. -/
theorem hits {b : Bank} {t : Wire} {w s : Nat}
    (h : t.all (fun k => Nat.blt (b.get (2^w) k) (Nat.pow 2 s)) = true) :
    ∀ i, i < t.size → b.get (2^w) (t.keyAt i) < 2^s := fun i _ => by
  have a : Nat.blt (b.get (2^w) (t.keyAt i)) (Nat.pow 2 s) = true := Wire.all_at h i
  rw [Nat.blt_eq] at a
  exact a

theorem delivered {send : Nat → Nat} {t : Wire} {s rows : Nat} (ht : t.sized = true)
    (hb : ∀ i, i < t.size → send (t.keyAt i) < 2^s) (row : t.eval send s = rows)
    (i : Nat) (hi : i < t.size) : send (t.keyAt i) = digit s rows i := by
  rw [← row]
  exact ((t.spec ht hb).2 i hi).symm

/-- Field `i` of `rows` is the lookup at field `i` of `keys`, possibly the miss value `2^w`. -/
theorem routed {b : Bank} {t : Wire} {w s k keys rows : Nat} (ht : t.sized = true)
    (hk : ∀ i, i < t.size → t.keyAt i < 2^k)
    (hb : ∀ i, i < t.size → b.get (2^w) (t.keyAt i) < 2^s)
    (order : t.eval (fun x => x) k = keys) (row : t.eval (b.get (2^w)) s = rows)
    (i : Nat) (hi : i < t.size) :
    b.get (2^w) (digit k keys i) = digit s rows i := by
  have e : t.keyAt i = digit k keys i := delivered (send := fun x => x) ht hk order i hi
  rw [← e]
  exact delivered ht hb row i hi

end Route

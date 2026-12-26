import Init

namespace Packed

abbrev Vec := Nat → Int
abbrev base (s : Nat) : Int := ((2^s : Nat) : Int)

def pack (s : Nat) : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => f 0 + base s * pack s n (fun i => f (i+1))

def digits (s : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 2^s * digits s n (fun i => f (i+1))

def total : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def Fits (s n : Nat) (f : Vec) : Prop :=
  ∀ i, i < n → 0 ≤ f i ∧ f i < base s

def masked (t p mask : Nat) : Nat := (p - (p &&& mask)) >>> t

variable {s t n : Nat}

theorem base_pos (s : Nat) : 0 < base s := by
  have := Nat.two_pow_pos s
  unfold base
  omega

theorem pack_eq {f g : Vec} (h : ∀ i, i < n → f i = g i) : pack s n f = pack s n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega), ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => h _ (by omega))]

theorem pack_add (s n : Nat) (f g : Vec) :
    pack s n (fun i => f i + g i) = pack s n f + pack s n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ih (fun i => f (i+1)) (fun i => g (i+1)), Int.mul_add]
    omega

theorem pack_mul (s n : Nat) (a : Int) (f : Vec) :
    pack s n (fun i => a * f i) = a * pack s n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih (fun i => f (i+1)),Int.mul_add,Int.mul_left_comm (base s)]

theorem pack_zero (s n : Nat) : pack s n (fun _ => 0) = 0 := by
  induction n <;> simp_all [pack]

theorem linear (s n m : Nat) (a : Vec) (f : Nat → Vec) :
    pack s n (fun i => total m fun j => a j * f j i) =
      total m (fun j => a j * pack s n (f j)) := by
  induction m with
  | zero => exact pack_zero s n
  | succ m ih => simp only [total, pack_add, pack_mul, ih]

theorem cast_digits (s n : Nat) (f : Nat → Nat) :
    (digits s n f : Int) = pack s n (fun i => (f i : Int)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [digits, pack, Int.natCast_add, Int.natCast_mul, ih]

theorem fits_cast {f : Vec} (h : Fits s n f) :
    (digits s n (fun i => (f i).toNat) : Int) = pack s n f := by
  rw [cast_digits]
  exact pack_eq fun i hi => Int.toNat_of_nonneg (h i hi).1

theorem digits_lt {f : Nat → Nat} (h : ∀ i, i < n → f i < 2^s) :
    digits s n f < 2^(s*n) := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, Nat.mul_succ, Nat.add_comm (s*n), Nat.pow_add]
    have k := ih (f := fun i => f (i+1)) fun i hi => h _ (by omega)
    have a := Nat.mul_le_mul_left (2^s) (Nat.succ_le_of_lt k)
    rw [Nat.mul_succ] at a
    have := h 0 (by omega)
    omega

theorem split_and {a b : Nat} (ha : a < 2^s) (hb : b < 2^s) (x y : Nat) :
    ((a + 2^s * x) &&& (b + 2^s * y)) = (a &&& b) + 2^s * (x &&& y) := by
  have e := Nat.mod_add_div ((a + 2^s * x) &&& (b + 2^s * y)) (2^s)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at e
  exact e.symm

theorem digits_and {f g : Nat → Nat} (hf : ∀ i, i < n → f i < 2^s)
    (hg : ∀ i, i < n → g i < 2^s) :
    (digits s n f &&& digits s n g) = digits s n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,digits,digits,split_and (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

def low (s n t : Nat) : Nat := digits s n fun _ => 2^t - 1

theorem clear {f : Nat → Nat} (ht : t ≤ s) (hf : ∀ i, i < n → f i < 2^s) :
    (digits s n f &&& low s n t) + 2^t * digits s n (fun i => f i / 2^t) = digits s n f := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have h' := Nat.two_pow_pos t
  unfold low
  rw [digits_and hf (fun _ _ => by omega)]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    have k := ih (f := fun i => f (i+1)) (fun i hi => hf _ (by omega))
    rw [digits,digits,digits,Nat.mul_add,Nat.mul_left_comm (2^t) (2^s)]
    rw [Nat.add_add_add_comm, Nat.mod_add_div, ← Nat.mul_add, k]

theorem masked_digits {f : Nat → Nat} (ht : t ≤ s) (hf : ∀ i, i < n → f i < 2^s) :
    masked t (digits s n f) (low s n t) = digits s n (fun i => f i / 2^t) := by
  unfold masked
  have k := clear ht hf
  have e : digits s n f - (digits s n f &&& low s n t) =
      2^t * digits s n (fun i => f i / 2^t) := by omega
  rw [Nat.shiftRight_eq_div_pow, e,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

end Packed

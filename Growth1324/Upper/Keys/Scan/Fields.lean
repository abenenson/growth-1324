import Growth1324.Upper.Rounding.Packed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Eight 22-bit fields in one natural word.

An entry `z` with `-6918 ≤ z ≤ 3138784` is stored as `z + 6918 < 2^22`.
Every operation below is one that the kernel evaluates on numerals. -/
namespace Word22
open Packed

variable {s n m : Nat}

theorem digits_congr {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    digits s n f = digits s n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,h 0 (by omega),
      ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem digits_const (s n c : Nat) :
    digits s n (fun _ => c) = c * digits s n (fun _ => 1) := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,digits,ih]
    ring

theorem digits_affine (s n c k : Nat) (f : Nat → Nat) :
    digits s n (fun j => c + k * f j) =
      c * digits s n (fun _ => 1) + k * digits s n f := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,digits,digits,ih (fun i => f (i+1))]
    ring

theorem digits_read {f : Nat → Nat} {j : Nat} (h : ∀ i, i < n → f i < 2^s) (hj : j < n) :
    digits s n f / 2^(s*j) % 2^s = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [digits,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ j =>
      rw [digits,Nat.mul_succ,Nat.add_comm (s*j) s,Nat.pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),Nat.div_eq_of_lt (h 0 (by omega)),
        Nat.zero_add]
      exact ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega)) (by omega)

theorem digits_inj {f g : Nat → Nat} (hf : ∀ i, i < n → f i < 2^s)
    (hg : ∀ i, i < n → g i < 2^s) :
    digits s n f = digits s n g ↔ ∀ i, i < n → f i = g i := by
  constructor
  · intro e i hi
    have a := digits_read hf hi
    rw [e,digits_read hg hi] at a
    exact a.symm
  · exact digits_congr

/-- Reading all fields back gives the residue. Higher bits are dropped, not reported. -/
theorem digits_fields (s n w : Nat) :
    digits s n (fun j => w / 2^(s*j) % 2^s) = w % 2^(s*n) := by
  induction n generalizing w with
  | zero => simp [digits,Nat.mod_one]
  | succ n ih =>
    have rest : digits s n (fun j => w / 2^(s*(j+1)) % 2^s) = w / 2^s % 2^(s*n) := by
      rw [← ih (w / 2^s)]
      apply digits_congr
      intro j _
      rw [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.mul_succ,Nat.add_comm (s*j)]
    rw [digits,rest,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mul_succ,
      Nat.add_comm (s*n) s,Nat.pow_add,Nat.mod_mul]

theorem digits_split (b m n : Nat) (f : Nat → Nat) :
    digits b (m+n) f = digits b m f + 2^(b*m) * digits b n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [digits]
  | succ m ih =>
    have e : digits b n (fun i => f (m+i+1)) = digits b n (fun i => f (m+1+i)) :=
      digits_congr fun i _ => congrArg f (by omega)
    have h := ih (fun i => f (i+1))
    rw [show m+1+n = (m+n)+1 by omega,digits,digits,h]
    change f 0 + 2^b * (_ + 2^(b*m) * digits b n (fun i => f (m+i+1))) = _
    rw [e,Nat.mul_succ,Nat.pow_add]
    ring

theorem digits_tail {b : Nat} {f : Nat → Nat} (h : ∀ i, i < m → f i < 2^b) :
    digits b (m+n) f / 2^(b*m) = digits b n (fun i => f (m+i)) := by
  rw [digits_split,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (digits_lt h),Nat.zero_add]

/-- One land and one equality decide every selected field. -/
theorem selected_iff {f g : Nat → Nat} (sel : Nat → Bool) (hg : ∀ i, i < n → g i < 2^s)
    (hf : ∀ i, i < n → sel i = true → f i < 2^s) :
    (digits s n g &&& digits s n (fun j => if sel j = true then 2^s-1 else 0)) =
        digits s n (fun j => if sel j = true then f j else 0) ↔
      ∀ j, j < n → sel j = true → g j = f j := by
  have pos := Nat.two_pow_pos s
  have mask (i : Nat) (_ : i < n) : (if sel i = true then 2^s-1 else 0) < 2^s := by
    split <;> omega
  have want (i : Nat) (hi : i < n) : (if sel i = true then f i else 0) < 2^s := by
    split
    next h => exact hf i hi h
    next => exact pos
  rw [digits_and hg mask,
    digits_inj (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hg i hi)) want]
  constructor
  · intro h j hj hs
    have e := h j hj
    rw [ite_eq_left hs,ite_eq_left hs,Nat.and_two_pow_sub_one_of_lt_two_pow (hg j hj)] at e
    exact e
  · intro h j hj
    by_cases hs : sel j = true
    · rw [ite_eq_left hs,ite_eq_left hs,Nat.and_two_pow_sub_one_of_lt_two_pow (hg j hj)]
      exact h j hj hs
    · rw [ite_eq_right hs,ite_eq_right hs,Nat.and_zero]

/-! ### The octet format -/

def field (w j : Nat) : Nat := (w >>> (22*j)) % 2^22

theorem field_lt {w j : Nat} : field w j < 2^22 := Nat.mod_lt _ (Nat.two_pow_pos 22)

theorem field_digits {f : Nat → Nat} {j : Nat} (h : ∀ i, i < 8 → f i < 2^22) (hj : j < 8) :
    field (digits 22 8 f) j = f j := by
  rw [field,Nat.shiftRight_eq_div_pow]
  exact digits_read h hj

theorem word_fields (w : Nat) : digits 22 8 (field w) = w % 2^176 := by
  have e : digits 22 8 (field w) = digits 22 8 (fun j => w / 2^(22*j) % 2^22) :=
    digits_congr fun j _ => by rw [field,Nat.shiftRight_eq_div_pow]
  exact e.trans (digits_fields 22 8 w)

def ones : Nat := digits 22 8 fun _ => 1
def ramp (s : Nat) : Nat := digits 22 8 fun r => min 7 (s+r)
def tailOnes (s : Nat) : Nat := 2^(22*(8-s)) * digits 22 s fun _ => 1

/-- For `s < 8`, drop the first `s` fields and fill the vacated positions with field seven. -/
def slide (s w : Nat) : Nat := (w % 2^176) >>> (22*s) + field w 7 * tailOnes s

theorem slide_eq {s w : Nat} (hs : s < 8) :
    slide s w = digits 22 8 (fun r => field w (min 7 (s+r))) := by
  have low : (w % 2^176) >>> (22*s) = digits 22 (8-s) (fun r => field w (s+r)) := by
    have h := digits_tail (b := 22) (m := s) (n := 8-s) (f := field w) fun _ _ => field_lt
    rw [show s+(8-s) = 8 by omega] at h
    rw [Nat.shiftRight_eq_div_pow,← word_fields]
    exact h
  have parts := digits_split 22 (8-s) s (fun r => field w (min 7 (s+r)))
  rw [show 8-s+s = 8 by omega] at parts
  have a : digits 22 (8-s) (fun r => field w (min 7 (s+r))) =
      digits 22 (8-s) (fun r => field w (s+r)) :=
    digits_congr fun r hr => congrArg (field w) (by omega)
  have b : digits 22 s (fun r => field w (min 7 (s+(8-s+r)))) =
      digits 22 s (fun _ => field w 7) :=
    digits_congr fun r _ => congrArg (field w) (by omega)
  rw [slide,low,parts,a,b,digits_const 22 s (field w 7),tailOnes]
  ring

/-! ### Evaluation control -/

/-- Matching on the argument makes the kernel reduce it to a numeral once.
The continuation then receives the numeral instead of the expression. -/
def strict {A : Type} (k : Nat) (f : Nat → A) : A :=
  match k with
  | 0 => f 0
  | m+1 => f (m+1)

theorem strict_eq {A : Type} (k : Nat) (f : Nat → A) : strict k f = f k := by
  cases k <;> rfl

def each (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && each p k

theorem each_iff {p : Nat → Bool} {k : Nat} :
    each p k = true ↔ ∀ i, i < k → p i = true := by
  induction k with
  | zero => exact iff_of_true rfl fun _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    rw [each,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,t⟩ i hi
      by_cases e : i = k
      · exact e.symm ▸ h
      · exact t i (by omega)
    · exact fun h => ⟨h k (by omega),fun i hi => h i (by omega)⟩

/-- A word table that agrees with `f` everywhere if it packs `f` and each stored value fits the field width.
The two hypotheses are checked once, by evaluation, for each supplied numeral. -/
def look (b k W : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < k then (W >>> (b*i)) % 2^b else f i

theorem look_eq {b k W : Nat} {f : Nat → Nat} (hW : W = digits b k f)
    (hf : ∀ i, i < k → f i < 2^b) : look b k W f = f := by
  funext i
  unfold look
  split
  next h => rw [hW,Nat.shiftRight_eq_div_pow,digits_read hf h]
  next => rfl

end Word22

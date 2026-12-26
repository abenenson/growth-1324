import Growth1324.Upper.Keys.Scan.Fields

/-! Move the fields of a packed word from a wide stride to a narrow one, all fields at once.

When `w ≤ S` and every value fits in `w` bits, `K` steps move `2^K` fields from stride `S`
to stride `w`. Each step applies one mask twice, shifts right by the current wide stride
and shifts left by the current narrow stride. -/
namespace FeatureColumns
open Packed Word22

/-! ### Masks -/

/-- Keep the low `t` bits of each field, of any word. -/
theorem land_low (s n t W : ℕ) (ht : t ≤ s) :
    W &&& low s n t = digits s n fun i => W / 2^(s*i) % 2^t := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have pos := Nat.two_pow_pos t
  have fit : ∀ i, i < n → (fun _ => 2^t-1 : ℕ → ℕ) i < 2^s := fun _ _ => by
    change 2^t-1 < 2^s
    omega
  have small : low s n t < 2^(s*n) := digits_lt fit
  have lt : W &&& low s n t < 2^(s*n) := Nat.lt_of_le_of_lt Nat.and_le_right small
  have trim : W &&& low s n t = (W % 2^(s*n)) &&& low s n t := by
    have e := Nat.and_mod_two_pow (a := W) (b := low s n t) (n := s*n)
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt small] at e
    exact e
  rw [trim,← digits_fields,low,digits_and (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos s)) fit]
  refine digits_congr fun i _ => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ht)]

/-- A one in each of `2^k` fields of `s` bits, by doubling. -/
def units (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => strict (units s k) fun u => Nat.add u (Nat.shiftLeft u (s*2^k))

theorem units_eq (s k : ℕ) : units s k = digits s (2^k) fun _ => 1 := by
  induction k with
  | zero => simp [units,digits]
  | succ k ih =>
    rw [units,strict_eq]
    change units s k + units s k <<< (s*2^k) = _
    rw [ih,pow_succ,Nat.mul_two,digits_split,Nat.shiftLeft_eq,Nat.mul_comm (2^(s*2^k))]

/-- The low `t` bits of each of `2^k` fields. -/
def mask (s k t : ℕ) : ℕ := strict (units s k) fun u => Nat.sub (Nat.shiftLeft u t) u

theorem mask_eq (s k t : ℕ) : mask s k t = low s (2^k) t := by
  rw [mask,strict_eq]
  change units s k <<< t - units s k = _
  rw [units_eq,low,digits_const s (2^k) (2^t-1),Nat.shiftLeft_eq,Nat.sub_mul,Nat.one_mul,
    Nat.mul_comm]

/-- The masks of all steps, first step first. -/
def masks : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | w, S, k+1 => mask (2*S) k w :: masks (2*w) (2*S) k

/-- Each entry becomes a numeral before the list is used. -/
def forceList {A : Type} : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | x::l, f => strict x fun x => forceList l fun l => f (x::l)

theorem forceList_eq {A : Type} (l : List ℕ) (f : List ℕ → A) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [forceList,strict_eq,ih]

/-! ### One step -/

/-- Join fields `2i` and `2i+1`: the second one moves down next to the first. -/
def step (w S M W : ℕ) : ℕ :=
  Nat.add (Nat.land W M) (Nat.shiftLeft (Nat.land (Nat.shiftRight W S) M) w)

/-- All steps. -/
def squeeze : ℕ → ℕ → List ℕ → ℕ → ℕ
  | _, _, [], W => W
  | w, S, M::l, W => strict (step w S M W) fun W => squeeze (2*w) (2*S) l W

theorem digits_join (s n c : ℕ) (f g : ℕ → ℕ) :
    digits s n f + c * digits s n g = digits s n fun i => f i + c * g i := by
  induction n generalizing f g with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,digits,digits,← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

/-- Pairs of fields at twice the stride are the same word. -/
theorem digits_pair (w n : ℕ) (v : ℕ → ℕ) :
    digits (2*w) n (fun i => v (2*i) + 2^w * v (2*i+1)) = digits w (2*n) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have e : digits (2*w) n (fun i => v (2*(i+1)) + 2^w * v (2*(i+1)+1)) =
        digits w (2*n) fun i => v (i+1+1) := by
      rw [← ih fun i => v (i+1+1)]
      refine digits_congr fun i _ => ?_
      rw [show 2*(i+1) = 2*i+1+1 by ring,show 2*i+1+1+1 = 2*i+1+1+1 from rfl]
    rw [digits,e,show 2*(n+1) = 2*n+1+1 by ring,digits,digits,two_mul w,pow_add]
    ring

theorem pair_lt {w : ℕ} {v : ℕ → ℕ} (small : ∀ i, v i < 2^w) (i : ℕ) :
    v (2*i) + 2^w * v (2*i+1) < 2^(2*w) := by
  have a := small (2*i)
  have b := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt (small (2*i+1)))
  rw [two_mul w,pow_add]
  rw [Nat.mul_succ] at b
  omega

theorem step_eq {w S k W : ℕ} {v : ℕ → ℕ} (h : w ≤ S) (small : ∀ i, v i < 2^w)
    (e : W = digits S (2^(k+1)) v) :
    step w S (mask (2*S) k w) W =
      digits (2*S) (2^k) fun i => v (2*i) + 2^w * v (2*i+1) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have read : ∀ j, j < 2^(k+1) → W / 2^(S*j) % 2^w = v j := by
    intro j hj
    have r := digits_read (s := S) (f := v) (fun i _ => Nat.lt_of_lt_of_le (small i) le) hj
    rw [← e] at r
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),r,Nat.mod_eq_of_lt (small j)]
  have twice : 2^(k+1) = 2*2^k := by rw [pow_succ,Nat.mul_comm]
  change (W &&& mask (2*S) k w) + ((W >>> S) &&& mask (2*S) k w) <<< w = _
  rw [mask_eq,land_low _ _ _ _ (by omega),land_low _ _ _ _ (by omega),Nat.shiftLeft_eq,
    Nat.mul_comm _ (2^w),digits_join]
  refine digits_congr fun i hi => ?_
  have first : W / 2^(2*S*i) % 2^w = v (2*i) := by
    rw [show 2*S*i = S*(2*i) by ring]
    exact read _ (by omega)
  have second : W >>> S / 2^(2*S*i) % 2^w = v (2*i+1) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,
      show S+2*S*i = S*(2*i+1) by ring]
    exact read _ (by omega)
  rw [first,second]

/-- Narrowing preserves all field values when `w ≤ S` and each value is below `2^w`. -/
theorem squeeze_eq (k : ℕ) : ∀ {w S W : ℕ} {v : ℕ → ℕ}, w ≤ S → (∀ i, v i < 2^w) →
    W = digits S (2^k) v → squeeze w S (masks w S k) W = digits w (2^k) v := by
  induction k with
  | zero =>
    intro w S W v _ _ e
    rw [masks,squeeze,e]
    simp [digits]
  | succ k ih =>
    intro w S W v h small e
    rw [masks,squeeze,strict_eq,step_eq h small e,
      ih (w := 2*w) (S := 2*S) (by omega) (pair_lt small) rfl,digits_pair,pow_succ,Nat.mul_comm]

/-! ### Short words -/

theorem digits_zero {s n : ℕ} {v : ℕ → ℕ} (h : ∀ i, i < n → v i = 0) : digits s n v = 0 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [digits,h 0 (by omega),ih fun i hi => h (i+1) (by omega)]; rfl

/-- Fields that are zero from `m` on add nothing. -/
theorem digits_short {s m n : ℕ} {v : ℕ → ℕ} (h : m ≤ n) (z : ∀ i, m ≤ i → v i = 0) :
    digits s n v = digits s m v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [digits_split,digits_zero fun i _ => z (m+i) (by omega),Nat.mul_zero,Nat.add_zero]

/-- The first `m` fields of a word. -/
theorem digits_first {s m n : ℕ} {v : ℕ → ℕ} (h : m ≤ n) (small : ∀ i, v i < 2^s) :
    digits s n v % 2^(s*m) = digits s m v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [digits_split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digits_lt fun i _ => small i)]

/-- One bit of each field, for a word whose fields fit. -/
theorem bit_fields {s m t : ℕ} {u : ℕ → ℕ} (h : t < s) (fit : ∀ i, i < m → u i < 2^s) :
    (digits s m u >>> t) &&& digits s m (fun _ => 1) = digits s m fun i => u i / 2^t % 2 := by
  have one : digits s m (fun _ => 1) = low s m 1 := rfl
  rw [one,land_low _ _ _ _ (by omega)]
  refine digits_congr fun i hi => ?_
  have split : 2^s = 2^t * 2^(s-t) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have two : 2 ∣ 2^(s-t) := dvd_pow_self 2 (by omega)
  have r := digits_read fit hi
  rw [← r,split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ two,pow_one,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^t)]

end FeatureColumns

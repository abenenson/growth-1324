import Growth1324.Upper.Rounding.Packed.Basic

namespace Packed

/-- r is the last reserve and k the number of *bits* per reserve. -/
def topMask (k r : Nat) : Nat := (2^k - 1) <<< (k*r)

def saturate (k r p : Nat) : Nat :=
  (p >>> k) + (p &&& topMask k r)

def rise (w r : Nat) (f : Vec) : Vec :=
  fun i => if i < w*r then f (w+i) else f i

def fall (w : Nat) (f : Vec) : Vec :=
  fun i => if i < w then 0 else f (i-w)

def insertZero (k zeroBlock p : Nat) : Nat :=
  zeroBlock + (p <<< k)

def Encodes (s n : Nat) (b : Int) (f : Vec) (p : Nat) : Prop :=
  (p : Int) = pack s n (fun i => f i + b)

variable {s n w r p : Nat} {b : Int} {f : Vec}

theorem append (s n m : Nat) (f : Vec) :
    pack s (n+m) f = pack s n f + base (s*n) * pack s m (fun i => f (n+i)) := by
  induction n generalizing f with
  | zero => simp [pack,base]
  | succ n ih =>
    rw [Nat.succ_add, pack, pack, ih, Nat.mul_succ, Nat.add_comm (s*n)]
    have e : (fun i => f (n+i+1)) = (fun i => f (n.succ+i)) := by
      funext i
      exact congrArg f (by omega)
    rw [e]
    unfold base
    rw [Nat.pow_add,Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem digits_append (s n m : Nat) (f : Nat → Nat) :
    digits s (n+m) f = digits s n f + 2^(s*n) * digits s m (fun i => f (n+i)) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, cast_digits, cast_digits, cast_digits, append]

theorem repr_digits (h : Encodes s n b f p) (v : Fits s n (fun i => f i + b)) :
    p = digits s n (fun i => (f i + b).toNat) := by
  exact Int.ofNat_inj.mp (h.trans (fits_cast v).symm)

theorem drop {a d : Nat} (h : Encodes s (a+d) b f p)
    (v : Fits s (a+d) (fun i => f i + b)) :
    Encodes s d b (fun i => f (a+i)) (p >>> (s*a)) := by
  have k : digits s a (fun i => (f i + b).toNat) < 2^(s*a) := by
    apply digits_lt
    intro i hi
    have hh := v i (by omega)
    dsimp only at hh
    unfold base at hh
    omega
  unfold Encodes
  rw [repr_digits h v, digits_append, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt k, Nat.zero_add, cast_digits]
  exact pack_eq fun i hi => Int.toNat_of_nonneg (v _ (by omega)).1

theorem top_piece {k j l u : Nat} (hl : l < 2^j) (hu : u < 2^k) :
    ((l + 2^j * u) &&& ((2^k - 1) <<< j)) = 2^j * u := by
  have e : (2^k - 1) <<< j = 0 + 2^j * (2^k - 1) := by
    rw [Nat.shiftLeft_eq, Nat.zero_add, Nat.mul_comm]
  rw [e, split_and hl (Nat.two_pow_pos _), Nat.and_two_pow_sub_one_of_lt_two_pow hu,
    Nat.and_zero, Nat.zero_add]

theorem top (h : Encodes s (w*r+w) b f p) (v : Fits s (w*r+w) (fun i => f i + b)) :
    ((p &&& topMask (s*w) r : Nat) : Int) =
      base (s*(w*r)) * pack s w (fun i => f (w*r+i) + b) := by
  have u : ∀ i, i < w*r+w → (f i + b).toNat < 2^s := by
    intro i hi
    have hh := v i hi
    dsimp only at hh
    unfold base at hh
    omega
  rw [repr_digits h v, digits_append, topMask, Nat.mul_assoc, top_piece
    (digits_lt (fun i hi => u i (by omega) : ∀ i, i < w*r → (f i + b).toNat < 2^s))
    (digits_lt (f := fun i => (f (w*r+i) + b).toNat) (n := w) (fun i hi => u _ (by omega))),
    Int.natCast_mul, cast_digits]
  exact congrArg (fun z => base (s*(w*r)) * z)
    (pack_eq fun i hi => Int.toNat_of_nonneg (v _ (by omega)).1)

theorem saturated (h : Encodes s (w*r+w) b f p) (v : Fits s (w*r+w) (fun i => f i + b)) :
    Encodes s (w*r+w) b (rise w r f) (saturate (s*w) r p) := by
  have ht := top h v
  rw [Nat.add_comm (w*r)] at h v
  have hd := drop (a := w) (d := w*r) h v
  unfold Encodes at hd ⊢
  rw [saturate, Int.natCast_add, ht, hd, append]
  congr 1
  · apply pack_eq
    intro i hi
    simp [rise,hi]
  · apply congrArg
    apply pack_eq
    intro i _
    simp [rise, show ¬ w*r+i < w*r by omega]

theorem inserted {z : Nat} (hz : Encodes s w b (fun _ => 0) z) (h : Encodes s n b f p) :
    Encodes s (n+w) b (fall w f) (insertZero (s*w) z p) := by
  unfold Encodes at *
  rw [insertZero, Nat.shiftLeft_eq, Nat.mul_comm p, Int.natCast_add, Int.natCast_mul, hz, h,
    Nat.add_comm n w, append]
  congr 1
  · apply pack_eq
    intro i hi
    simp [fall,hi]
  · apply congrArg (fun x => base (s*w) * x)
    apply pack_eq
    intro i _
    simp [fall, show ¬ w+i < w by omega]

end Packed

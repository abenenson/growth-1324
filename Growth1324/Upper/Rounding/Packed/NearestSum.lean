import Growth1324.Upper.Rounding.Packed.Basic

namespace Packed

inductive Mode where
  | down | up | nearest
  deriving DecidableEq

def delta (t : Nat) : Mode → Int
  | .down => 0
  | .up => base t - 1
  | .nearest => base t / 2

def rd (t : Nat) (m : Mode) (x : Int) : Int :=
  (x + delta t m) / base t

def adjusted (t : Nat) (b : Int) (m : Nat → Mode) (f : Vec) : Vec :=
  fun i => f i + delta t (m i) + base t * b

def applyRound (t p offsets mask : Nat) : Nat := masked t (p + offsets) mask

variable {s n t : Nat} {b : Int} {m : Nat → Mode} {f : Vec}

theorem offset_lt (t : Nat) (m : Mode) : 0 ≤ delta t m ∧ delta t m < base t := by
  have := base_pos t
  cases m <;> simp only [delta] <;> omega

theorem floor_spec (t : Nat) (x : Int) :
    rd t .down x * base t ≤ x ∧ x < rd t .down x * base t + base t := by
  simp only [rd, delta, Int.add_zero]
  exact (Int.ediv_eq_iff_of_pos (base_pos t)).mp rfl

theorem ceil_spec (t : Nat) (x : Int) :
    rd t .up x * base t - base t < x ∧ x ≤ rd t .up x * base t := by
  have h := (Int.ediv_eq_iff_of_pos (base_pos t) (x := x + (base t - 1))).mp rfl
  simp only [rd, delta]
  omega
/-- The signed rounding error after rescaling is greater than minus half a unit and at most half a unit, so ties round upward. -/
theorem nearest_spec (t : Nat) (x : Int) :
    -(base t) < 2 * (rd t .nearest x * base t - x) ∧
      2 * (rd t .nearest x * base t - x) ≤ base t := by
  have h := (Int.ediv_eq_iff_of_pos (base_pos t) (x := x + base t / 2)).mp rfl
  simp only [rd, delta]
  omega

theorem exact_multiple (t : Nat) (x : Int) (m : Mode) :
    rd t m (base t * x) = x := by
  have h := offset_lt t m
  apply (Int.ediv_eq_iff_of_pos (base_pos t)).mpr
  rw [Int.mul_comm (base t)]
  omega

theorem zero_shift (m : Mode) (x : Int) : rd 0 m x = x := by
  simpa [base] using exact_multiple 0 x m

theorem signed {p : Nat} (ht : t ≤ s) (h : Fits s n f) (hp : (p : Int) = pack s n f) :
    (masked t p (low s n t) : Int) = pack s n (fun i => f i / base t) := by
  have e : p = digits s n (fun i => (f i).toNat) := Int.ofNat_inj.mp (hp.trans (fits_cast h).symm)
  have hf : ∀ i, i < n → (f i).toNat < 2^s := by
    intro i hi
    have hh := h i hi
    unfold base at hh
    omega
  rw [e, masked_digits ht hf, cast_digits]
  apply pack_eq
  intro i hi
  change ((↑(f i).toNat : Int) / base t) = _
  rw [Int.toNat_of_nonneg (h i hi).1]

theorem directed {p offsets mask : Nat} (ht : t < s)
    (hp : (p : Int) = pack s n (fun i => f i + base t * b))
    (ho : (offsets : Int) = pack s n (fun i => delta t (m i)))
    (hl : mask = low s n t) (h : Fits s n (adjusted t b m f)) :
    (applyRound t p offsets mask : Int) = pack s n (fun i => rd t (m i) (f i) + b) := by
  have he : ((p + offsets : Nat) : Int) = pack s n (adjusted t b m f) := by
    rw [Int.natCast_add, hp, ho, ← pack_add]
    apply pack_eq
    intro i _
    unfold adjusted
    omega
  rw [applyRound, hl, signed (Nat.le_of_lt ht) h he]
  apply pack_eq
  intro i _
  unfold adjusted rd
  exact Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos t))

/-- The input is a signed packed sum. Bias is supplied in units of the output. -/
def roundInt (t : Nat) (x bias : Int) (offsets mask : Nat) : Nat :=
  applyRound t (x + base t * bias).toNat offsets mask

theorem biased {x bias : Int} {offsets mask : Nat} (ht : t < s)
    (hx : x = pack s n f) (hb : bias = pack s n (fun _ => b))
    (ho : (offsets : Int) = pack s n (fun i => delta t (m i)))
    (hl : mask = low s n t) (h : Fits s n (fun i => f i + base t * b))
    (hadj : Fits s n (adjusted t b m f)) :
    (roundInt t x bias offsets mask : Int) = pack s n (fun i => rd t (m i) (f i) + b) := by
  refine directed ht ?_ ho hl hadj
  rw [hx, hb, ← pack_mul, ← pack_add, ← fits_cast h]
  simp

end Packed

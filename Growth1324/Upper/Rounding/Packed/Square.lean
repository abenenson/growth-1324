import Growth1324.Upper.Rounding.Packed.Blocks

namespace Packed

def shifted (d i : Nat) (y : Vec) : Vec :=
  fun j => if i ≤ j ∧ j-i < d then y (j-i) else 0

def coeff (d : Nat) (y : Vec) : Vec :=
  fun j => total d fun i => y i * shifted d i y j

def mirror (m : Nat) (x : Vec) : Vec :=
  fun i => if i < m then x i else x (2*m-1-i)

def squares (m : Nat) (x : Vec) : Int := total m fun i => x i * x i

def squareRead (s m : Nat) (y : Int) (bias : Nat) : Int :=
  (((((y*y + (bias : Int)).toNat >>> (s*(2*m-1))) % 2^s : Nat) : Int) - base (s-1))

variable {s n d m w : Nat} {x y : Vec}

theorem total_eq (h : ∀ i, i < n → x i = y i) : total n x = total n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_append (m n : Nat) (f : Vec) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Nat.add_succ,total,ih,total,Int.add_assoc]

theorem total_rev (n : Nat) (f : Vec) : total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, total_append, Nat.add_comm 1 n]
    have e : (fun i => f (n+1-1-(1+i))) = (fun i => f (n-1-i)) := by
      funext i
      exact congrArg f (by omega)
    rw [e, ih]
    simp [total,Int.add_comm]

theorem shifted_pack {i : Nat} (hi : i+d ≤ n) :
    pack s n (shifted d i y) = base (s*i) * pack s d y := by
  let r := n-(i+d)
  have len : n = i+(d+r) := by unfold r; omega
  have e₀ : pack s i (shifted d i y) = 0 := by
    rw [← pack_zero s i]
    exact pack_eq fun j hj => ite_eq_right (by omega)
  have e₁ : pack s d (fun j => shifted d i y (i+j)) = pack s d y := by
    apply pack_eq
    intro j hj
    simp [shifted,hj]
  have e₂ : pack s r (fun j => shifted d i y (i+(d+j))) = 0 := by
    rw [← pack_zero s r]
    exact pack_eq fun j _ => ite_eq_right (by omega)
  rw [len, append, e₀, append s d r, e₁, e₂, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem convolve {k : Nat} (h : k+d ≤ n+1) :
    pack s n (fun j => total k fun i => y i * shifted d i y j) =
      pack s k y * pack s d y := by
  rw [linear s n k y (fun i => shifted d i y)]
  induction k with
  | zero => simp [pack,total]
  | succ k ih =>
    rw [total, ih (by omega), shifted_pack (by omega : k+d ≤ n), append s k 1]
    have e : pack s 1 (fun i => y (k+i)) = y k := by simp [pack]
    rw [e, Int.add_mul]
    congr 1
    ac_rfl

theorem square_pack (s d : Nat) (y : Vec) :
    pack s (d+d-1) (coeff d y) = pack s d y * pack s d y := by
  exact convolve (by omega)

theorem center (m : Nat) (x : Vec) :
    coeff (2*m) (mirror m x) (2*m-1) = 2 * squares m x := by
  have refl : ∀ i, i < 2*m →
      shifted (2*m) i (mirror m x) (2*m-1) = mirror m x i := by
    intro i hi
    unfold shifted
    rw [ite_eq_left (by omega)]
    unfold mirror
    split <;> split <;> first | rfl | omega | exact congrArg x (by omega)
  have e : coeff (2*m) (mirror m x) (2*m-1) = squares (2*m) (mirror m x) := by
    apply total_eq
    intro i hi
    rw [refl i hi]
  rw [e, show 2*m = m+m by omega, squares, total_append, Int.two_mul]
  congr 1
  · exact total_eq fun i hi => by simp [mirror,hi]
  · unfold squares
    rw [← total_rev m (fun i => x i * x i)]
    apply total_eq
    intro i _
    have h : 2*m-1-(m+i) = m-1-i := by omega
    simp [mirror,h,show ¬ m+i < m by omega]

theorem sum_bound {c : Nat} (h : ∀ i, i < n → (x i).natAbs ≤ c) :
    (total n x).natAbs ≤ n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

theorem coeff_bound (hy : ∀ i, i < d → (y i).natAbs < 2^w) (j : Nat) :
    (coeff d y j).natAbs ≤ d * 2^(2*w) := by
  rw [Nat.two_mul, Nat.pow_add]
  apply sum_bound
  intro i hi
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul (Nat.le_of_lt (hy i hi))
  unfold shifted
  split
  · exact Nat.le_of_lt (hy _ (by omega))
  · exact Nat.zero_le _

theorem coeff_fits (hs : 0 < s) (hc : d * 2^(2*w) < 2^(s-1))
    (hy : ∀ i, i < d → (y i).natAbs < 2^w) :
    Fits s (d+d-1) (fun j => coeff d y j + base (s-1)) := by
  intro j _
  dsimp only
  have e : 2^s = 2^(s-1) * 2 := by
    rw [← Nat.pow_succ,show (s-1).succ = s by omega]
  have k := coeff_bound hy j
  unfold base
  rw [e]
  omega

theorem digit_at {j : Nat} (hj : j < n) (h : Fits s n x) :
    pack s n x / base (s*j) % base s = x j := by
  have lo : Fits s j x := fun i hi => h _ (by omega)
  have bound := digits_lt (n := j) (s := s) (f := fun i => (x i).toNat) (by
    intro i hi
    have a := lo i hi
    unfold base at a
    omega)
  have e : pack s j x / base (s*j) = 0 := by
    rw [← fits_cast lo]
    unfold base
    rw [Int.ofNat_ediv_ofNat, Nat.div_eq_of_lt bound]
    rfl
  have len : n = j+(n-j-1+1) := by omega
  rw [len,append, Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos _)),
    e, Int.zero_add, pack, Nat.add_zero, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (h j hj).1 (h j hj).2]

theorem high_invisible (s j : Nat) (v h b : Int) :
    ((v + base (s*(j+1)) * h) * (v + base (s*(j+1)) * h) + b) / base (s*j) % base s =
    (v*v+b) / base (s*j) % base s := by
  have e : base (s*(j+1)) = base (s*j) * base s := by
    unfold base
    rw [Nat.mul_succ, Nat.pow_add, Int.natCast_mul]
  have k : (v + base (s*(j+1)) * h) * (v + base (s*(j+1)) * h) + b =
      (v*v+b) + base (s*j) * (base s * (h * (v + v + base (s*(j+1)) * h))) := by
    rw [e]
    grind
  rw [k, Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos _)), Int.add_mul_emod_self_left]

/-- Signed, possibly with arbitrary higher lanes. Only the low 2m fields are mirrored. -/
theorem extract {input high : Int} {bias : Nat} (hm : 0 < m) (hs : 0 < s)
    (hx : ∀ i, i < m → (x i).natAbs < 2^w)
    (hc : 2*m * 2^(2*w) < 2^(s-1))
    (hin : input = pack s (2*m) (mirror m x) + base (s*(2*m)) * high)
    (hb : (bias : Int) = pack s (2*m+2*m-1) (fun _ => base (s-1))) :
    squareRead s m input bias = 2 * squares m x := by
  have hy : ∀ i, i < 2*m → (mirror m x i).natAbs < 2^w := by
    intro i hi
    unfold mirror
    split <;> exact hx _ (by omega)
  have v := coeff_fits hs hc hy
  have key := digit_at (j := 2*m-1) (by omega) v
  rw [pack_add, square_pack] at key
  have en : 2*m-1+1 = 2*m := by omega
  have highEq := high_invisible s (2*m-1) (pack s (2*m) (mirror m x)) high (bias : Int)
  rw [en] at highEq
  have pos : 0 ≤ input * input + (bias : Int) := by
    rw [← Int.natAbs_mul_self]
    omega
  rw [squareRead, Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv,
    Int.toNat_of_nonneg pos, hin]
  change (_ / base (s*(2*m-1)) % base s) - _ = _
  rw [highEq, hb, key, center]
  omega

end Packed

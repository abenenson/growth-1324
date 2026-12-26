import Growth1324.Upper.Rounding.Packed.NearestSum
import Growth1324.Upper.Rounding.Packed.Blocks

namespace Packed

abbrev Q : Nat := 2^30

def mix (q : Nat) (x y : Int) : Int :=
  (q : Int) * x + ((Q - q : Nat) : Int) * y

def step (q up close offsets mask : Nat) : Nat :=
  applyRound 30 (q * up + (Q - q) * close) offsets mask

def token (k r q up close zeroBlock offsets mask : Nat) : Nat :=
  step q (saturate k r up) (insertZero k zeroBlock close) offsets mask

def next (w r q : Nat) (m : Nat → Mode) (x y : Vec) : Vec :=
  fun i => rd 30 (m i) (mix q (rise w r x i) (fall w y i))

variable {a w r n q up close z offsets mask : Nat} {b : Int} {m : Nat → Mode} {x y : Vec}

theorem weights (hq : q < Q) : (q : Int) + ((Q-q : Nat) : Int) = base 30 := by
  unfold base
  unfold Q at *
  omega

theorem mix_bias (hq : q < Q) (u v b : Int) :
    mix q (u+b) (v+b) = mix q u v + base 30 * b := by
  unfold mix
  rw [← weights hq, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

theorem mix_bound (hq : q < Q) (u v : Int) (hu : 0 ≤ u ∧ u < base a)
    (hv : 0 ≤ v ∧ v < base a) (mode : Mode) :
    0 ≤ mix q u v + delta 30 mode ∧ mix q u v + delta 30 mode < base (30+a) := by
  have hu' : u ≤ base a - 1 := by omega
  have hv' : v ≤ base a - 1 := by omega
  have h := Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg q))
    (Int.mul_le_mul_of_nonneg_left hv' (Int.natCast_nonneg (Q-q)))
  rw [← Int.add_mul, weights hq, Int.mul_sub, Int.mul_one] at h
  have lo := Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg q) hu.1)
    (Int.mul_nonneg (Int.natCast_nonneg (Q-q)) hv.1)
  have pow : base (30+a) = base 30 * base a := by
    unfold base
    rw [Nat.pow_add, Int.natCast_mul]
  rw [pow]
  have := offset_lt 30 mode
  unfold mix
  omega
/-- With the encoding, range, offset and mask hypotheses, the packed step encodes the rounded mixture in every field. -/
theorem step_ok (hq : q < Q)
    (hx : Encodes (30+a) n b x up) (hy : Encodes (30+a) n b y close)
    (vx : Fits a n (fun i => x i + b)) (vy : Fits a n (fun i => y i + b))
    (ho : (offsets : Int) = pack (30+a) n (fun i => delta 30 (m i)))
    (hl : mask = low (30+a) n 30) (ha : 0 < a) :
    Encodes (30+a) n b (fun i => rd 30 (m i) (mix q (x i) (y i)))
      (step q up close offsets mask) := by
  unfold Encodes at *
  unfold step
  refine directed (f := fun i => mix q (x i) (y i)) (b := b) (by omega) ?_ ho hl ?_
  · rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hx, hy,
      ← pack_mul, ← pack_mul, ← pack_add]
    exact pack_eq fun i _ => mix_bias hq (x i) (y i) b
  · intro i hi
    have e := mix_bound hq _ _ (vx i hi) (vy i hi) (m i)
    rw [mix_bias hq] at e
    unfold adjusted
    rw [Int.add_right_comm]
    exact e

theorem step_fits (hq : q < Q) (vx : Fits a n (fun i => x i + b))
    (vy : Fits a n (fun i => y i + b)) (m : Nat → Mode) :
    Fits a n (fun i => rd 30 (m i) (mix q (x i) (y i)) + b) := by
  intro i hi
  have e := mix_bound hq _ _ (vx i hi) (vy i hi) (m i)
  rw [mix_bias hq, Int.add_right_comm] at e
  dsimp only [rd]
  rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt (base_pos 30))]
  refine ⟨(Int.ediv_nonneg_iff_of_pos (base_pos 30)).mpr e.1,
    (Int.ediv_lt_iff_lt_mul (base_pos 30)).mpr ?_⟩
  rw [Int.mul_comm (base a)]
  have pow : base (30+a) = base 30 * base a := by
    unfold base
    rw [Nat.pow_add, Int.natCast_mul]
  rw [← pow]
  exact e.2

theorem widen (v : Fits a n x) : Fits (30+a) n x := by
  intro i hi
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 30+a by omega)
  have h := v i hi
  unfold base at *
  omega
/-- Under the packing and range hypotheses, the token operation encodes the rounded mixtures after the two reserve shifts. -/
theorem token_ok (ha : 0 < a) (hq : q < Q)
    (hx : Encodes (30+a) (w*r+w) b x up)
    (hy : Encodes (30+a) (w*r) b y close)
    (hz : Encodes (30+a) w b (fun _ => 0) z)
    (vx : Fits a (w*r+w) (fun i => x i + b)) (vy : Fits a (w*r) (fun i => y i + b))
    (vb : 0 ≤ b ∧ b < base a)
    (ho : (offsets : Int) = pack (30+a) (w*r+w) (fun i => delta 30 (m i)))
    (hl : mask = low (30+a) (w*r+w) 30) :
    Encodes (30+a) (w*r+w) b (next w r q m x y)
      (token ((30+a)*w) r q up close z offsets mask) := by
  refine step_ok hq (saturated hx (widen vx)) (inserted hz hy) ?_ ?_ ho hl ha
  · intro i hi
    dsimp only [rise]
    split
    · exact vx _ (by omega)
    · exact vx _ hi
  · intro i hi
    dsimp only [fall]
    split
    · simpa using vb
    · exact vy _ (by omega)

theorem reserve_zero (hw : 0 < w) (r q : Nat) (m : Nat → Mode) (x y : Vec) :
    next w r q m x y 0 = rd 30 (m 0) ((q : Int) * rise w r x 0) := by
  simp [next,fall,hw,mix]

theorem last_open (i : Nat) :
    rise w r x (w*r+i) = x (w*r+i) := by
  simp [rise,show ¬ w*r+i < w*r by omega]

end Packed

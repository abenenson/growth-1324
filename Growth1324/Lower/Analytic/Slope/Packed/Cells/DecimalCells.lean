module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SeriesLaws

/-! # A packed coefficient as a decimal cell

`cellAt n a k` rounds the two interval endpoints of limb `k` outward on the `10⁻²⁰` grid. The flag of
the cell is set exactly when the series has a clean flag, so a series with a set flag gives a refused cell. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology Spatial
noncomputable section

/-! ## 1. Reading limbs

The width `w` stays a variable here, so no large power is evaluated. -/

namespace Read

theorem dig_succ (w n : ℕ) (f : ℕ → ℕ) : dig w (n+1) f = 2^(w*n)*f n+dig w n f := by
  unfold dig
  rw [sum_range_succ]
  ring

theorem dig_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) : dig w n f < 2^(w*n) := by
  induction n with
  | zero => simp [dig]
  | succ n ih =>
    have a := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have b := Nat.mul_le_mul_left (2^(w*n)) (Nat.succ_le_of_lt (h n (Nat.lt_succ_self n)))
    rw [dig_succ,show w*(n+1) = w*n+w by ring,pow_add]
    calc 2^(w*n)*f n+dig w n f < 2^(w*n)*f n+2^(w*n) := Nat.add_lt_add_left a _
      _ = 2^(w*n)*(f n).succ := (Nat.mul_succ _ _).symm
      _ ≤ 2^(w*n)*2^w := b

/-- Limb `k` of a number with limbs `f`. -/
theorem digit {w n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) {k : ℕ} (hk : k < n) :
    dig w n f/2^(w*k)%2^w = f k := by
  induction n with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    have low : ∀ i < n, f i < 2^w := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have p : 0 < 2^(w*k) := Nat.two_pow_pos _
    rw [dig_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|e
    · obtain ⟨j,e⟩ : ∃ j, n = k+1+j := ⟨n-(k+1),by omega⟩
      have s : 2^(w*n)*f n = 2^(w*k)*(2^w*(2^(w*j)*f n)) := by
        rw [show w*n = w*k+(w+w*j) by rw [e]; ring,pow_add,pow_add]
        ring
      rw [s,Nat.mul_add_div p,Nat.mul_add_mod]
      exact ih low l
    rw [e] at p ⊢
    rw [Nat.mul_add_div p,Nat.div_eq_of_lt (dig_lt low),Nat.add_zero,
      Nat.mod_eq_of_lt (h n (Nat.lt_succ_self n))]

theorem ones_dig {w : ℕ} (pos : 0 < w) (n : ℕ) : (2^(w*n)-1)/(2^w-1) = dig w n fun _ ↦ 1 := by
  have two : 2 ≤ 2^w := by
    calc 2 = 2^1 := (pow_one 2).symm
      _ ≤ 2^w := Nat.pow_le_pow_right (by norm_num) pos
  unfold dig
  rw [pow_mul,← Nat.geomSum_eq two n]
  exact sum_congr rfl fun k _ ↦ by rw [one_mul,pow_mul]

/-- With an offset `H` in every limb, two's complement shows the shifted centers. -/
theorem centers {w n H x : ℕ} (pos : 0 < w) {c : ℕ → ℤ} (h : (x : ℤ) ≡ sig w n c [ZMOD 2^(w*n)])
    (b : ∀ k < n, 0 ≤ c k+(H : ℤ) ∧ c k+(H : ℤ) < 2^w) {k : ℕ} (hk : k < n) :
    (((x+H*((2^(w*n)-1)/(2^w-1)))%2^(w*n)/2^(w*k)%2^w : ℕ) : ℤ) = c k+(H : ℤ) := by
  obtain ⟨d,dc⟩ : ∃ d : ℕ → ℕ, ∀ i < n, (d i : ℤ) = c i+(H : ℤ) :=
    ⟨fun i ↦ (c i+(H : ℤ)).toNat,fun i hi ↦ Int.toNat_of_nonneg (b i hi).1⟩
  have dl : ∀ i < n, d i < 2^w := fun i hi ↦ by
    have e := (b i hi).2
    rw [← dc i hi] at e
    exact_mod_cast e
  have cast : ((dig w n d : ℕ) : ℤ) = sig w n c+(H : ℤ)*((dig w n fun _ ↦ 1 : ℕ) : ℤ) := by
    unfold dig sig
    push_cast
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [dc i (mem_range.mp hi)]
    ring
  have m : ((x+H*(dig w n fun _ ↦ 1) : ℕ) : ℤ) ≡ ((dig w n d : ℕ) : ℤ) [ZMOD ((2^(w*n) : ℕ) : ℤ)] := by
    rw [cast,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact h.add_right _
  have e : (x+H*(dig w n fun _ ↦ 1))%2^(w*n) = dig w n d%2^(w*n) := Int.natCast_modEq_iff.mp m
  rw [ones_dig pos,e,Nat.mod_eq_of_lt (dig_lt dl),digit dl hk,dc k hk]

theorem shifted {c : ℤ} {g p q : ℕ} (a : |c| ≤ (g : ℤ)) (b : g < p) (e : q = 2*p) :
    0 ≤ c+(p : ℤ) ∧ c+(p : ℤ) < (q : ℤ) := by
  obtain ⟨u,v⟩ := abs_le.mp a
  have b' : (g : ℤ) < p := by exact_mod_cast b
  have e' : (q : ℤ) = 2*p := by exact_mod_cast e
  constructor <;> linarith
end Read

/-! ## 2. The stored center and radius enclose the coefficient -/

set_option exponentiation.threshold 400 in
theorem center_near {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (h : Rel n m s a f) (le : m ≤ n) (z : a.b = 0)
    {k : ℕ} (hk : k < m) : |tay f s k*2^112-(center n a.x k : ℝ)| ≤ (limb a.r k : ℝ) := by
  obtain ⟨c,ρ,γ,R,q⟩ := h.2 z
  have kn := hk.trans_le le
  have small : (2:ℕ)^186 ≤ 2^383 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have wide : (2:ℕ)^186 ≤ 2^384 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have twice : (2:ℕ)^384 = 2*2^383 := pow_succ' 2 383
  have room : ∀ i < n, 0 ≤ c i+((2^383 : ℕ) : ℤ) ∧ c i+((2^383 : ℕ) : ℤ) < 2^384 := fun i hi ↦ by
    have t := Read.shifted (R.le i hi) ((R.room i hi).2.trans_le small) twice
    exact ⟨t.1,by exact_mod_cast t.2⟩
  have cen : center n a.x k = c k := by
    have e := Read.centers (w := 384) (H := 2^383) (by norm_num) R.x room kn
    unfold center limb onesOf
    rw [e,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_right]
  have rad : limb a.r k = ρ k := by
    unfold limb
    rw [R.r]
    exact Read.digit (fun i hi ↦ (R.room i hi).1.trans_le wide) kn
  rw [cen,rad]
  exact q k hk

/-! ## 3. The decimal cell -/

/-- Coefficient `k` of a packed series of length `n`, rounded outward to 20 digits. -/
def cellAt (n : ℕ) (a : Pk) (k : ℕ) : Compact.Cell (12+8) :=
  ⟨(center n a.x k-(limb a.r k : ℤ))*10^20/2^112,-(-((center n a.x k+(limb a.r k : ℤ))*10^20)/2^112),
    Nat.beq a.b 0⟩

theorem cellAt_flag {n : ℕ} {a : Pk} {k : ℕ} (h : (cellAt n a k).ok = true) : a.b = 0 :=
  Nat.eq_of_beq_eq_true h

theorem cell_scale : ((Compact.scale (12+8) : ℤ) : ℝ) = 10^20 := by norm_num [Compact.scale]

/-- THE CELL IS SOUND for a series with a clean flag. -/
theorem cellAt_bound {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (h : Rel n m s a f) (le : m ≤ n) (z : a.b = 0)
    {k : ℕ} (hk : k < m) : Bound (cellAt n a k) (tay f s k) := by
  obtain ⟨u,v⟩ := abs_le.mp (center_near h le z hk)
  have ok : (cellAt n a k).ok = true := by
    change Nat.beq a.b 0 = true
    rw [z]
    exact Nat.beq_refl 0
  refine ⟨ok,?_⟩
  unfold cellAt
  generalize center n a.x k = C at u v ⊢
  generalize limb a.r k = R at u v ⊢
  have p : (2:ℤ)^112 ≠ 0 := by positivity
  have Q : (0:ℝ) < 2^112 := by positivity
  have l : (C-(R : ℤ))*10^20/2^112*2^112 ≤ (C-(R : ℤ))*10^20 := Int.ediv_mul_le _ p
  have r : -((C+(R : ℤ))*10^20)/2^112*2^112 ≤ -((C+(R : ℤ))*10^20) := Int.ediv_mul_le _ p
  have l' : (((C-(R : ℤ))*10^20/2^112 : ℤ) : ℝ)*2^112 ≤ ((C : ℝ)-(R : ℝ))*10^20 := by exact_mod_cast l
  have r' : ((-((C+(R : ℤ))*10^20)/2^112 : ℤ) : ℝ)*2^112 ≤ -(((C : ℝ)+(R : ℝ))*10^20) := by exact_mod_cast r
  constructor
  · rw [cell_scale]
    refine le_of_mul_le_mul_right (l'.trans ?_) Q
    linarith
  rw [cell_scale]
  dsimp only
  rw [Int.cast_neg]
  refine le_of_mul_le_mul_right ?_ Q
  linarith

/-! ## 4. A stored cell around the computed one -/

/-- `s` contains `c`, and both flags are clean. The stored cell may be wider, never narrower. -/
def fits {p : ℕ} (c s : Compact.Cell p) : Bool :=
  (c.ok && s.ok) && (decide (s.lo ≤ c.lo) && decide (c.hi ≤ s.hi))

theorem fits_sound {p : ℕ} {c s : Compact.Cell p} {r : ℝ} (h : c.ok = true → Bound c r) (g : fits c s = true) :
    Bound s r := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨a,b⟩,l,u⟩ := g
  obtain ⟨x,y⟩ := (h a).mem
  exact ⟨b,(Int.cast_le.mpr l).trans x,y.trans (Int.cast_le.mpr u)⟩

theorem cell_fits {n m : ℕ} {s : ℝ} {a : Pk} {f : ℝ → ℝ} (h : Rel n m s a f) (le : m ≤ n) {k : ℕ} (hk : k < m)
    {c : Compact.Cell (12+8)} (g : fits (cellAt n a k) c = true) : Bound c (tay f s k) :=
  fits_sound (fun z ↦ cellAt_bound h le (cellAt_flag z) hk) g

end
end Domino.Motif.Eight.Arith.Pack

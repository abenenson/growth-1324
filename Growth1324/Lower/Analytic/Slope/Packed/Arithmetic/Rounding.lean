module

public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.StoredSeries

/-! # Convolutions and rounding

The number of dropped bits is a variable `p`. The bounds here are the only place
where the length enters through `n ≤ 2^r`. `Products` applies them with `n ≤ 1000` and `r = 10`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Finset Filter Topology

/-- Convolution of natural limbs. -/
def convN (c d : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range (k+1), c i*d (k-i)

theorem convN_cast (c d : ℕ → ℕ) (k : ℕ) :
    ((convN c d k : ℕ) : ℤ) = conv (fun i ↦ (c i : ℤ)) (fun i ↦ (d i : ℤ)) k := by
  simp [convN,conv]

theorem convN_le {n A B : ℕ} {c d : ℕ → ℕ} (hc : ∀ i < n, c i ≤ A) (hd : ∀ i < n, d i ≤ B) {k : ℕ}
    (hk : k < n) : convN c d k ≤ n*(A*B) := by
  calc convN c d k ≤ ∑ _i ∈ range (k+1), A*B := sum_le_sum fun i hi ↦ by
        have := mem_range.mp hi
        exact Nat.mul_le_mul (hc i (by omega)) (hd _ (by omega))
    _ = (k+1)*(A*B) := by simp
    _ ≤ n*(A*B) := Nat.mul_le_mul_right _ hk

/-- At most `2^r` terms with factors bounded above by `2^a` and `2^b`, inclusive. -/
theorem convN_pow {n r a b v : ℕ} (hn : n ≤ 2^r) (hv : r+(a+b) ≤ v) {c d : ℕ → ℕ} (hc : ∀ i < n, c i ≤ 2^a)
    (hd : ∀ i < n, d i ≤ 2^b) {k : ℕ} (hk : k < n) : convN c d k ≤ 2^v := by
  refine (convN_le hc hd hk).trans ((Nat.mul_le_mul_right _ hn).trans ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hv

theorem conv_abs {n : ℕ} {c d : ℕ → ℤ} {γ δ : ℕ → ℕ} (hc : ∀ i < n, |c i| ≤ γ i) (hd : ∀ i < n, |d i| ≤ δ i)
    {k : ℕ} (hk : k < n) : |conv c d k| ≤ convN γ δ k := by
  rw [convN_cast,conv,conv]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have := mem_range.mp hi
  rw [abs_mul]
  exact mul_le_mul (hc i (by omega)) (hd _ (by omega)) (abs_nonneg _) (Int.natCast_nonneg _)

/-- Error of one coefficient of a product, in real numbers. -/
theorem conv_error {F G : ℕ → ℝ} {c d : ℕ → ℤ} {ρ σ γ δ : ℕ → ℕ} {k : ℕ} {S : ℝ}
    (hF : ∀ i ≤ k, |F i*S-c i| ≤ (ρ i : ℝ)) (hG : ∀ i ≤ k, |G i*S-d i| ≤ (σ i : ℝ)) (hc : ∀ i ≤ k, |c i| ≤ γ i)
    (hd : ∀ i ≤ k, |d i| ≤ δ i) :
    |(∑ i ∈ range (k+1), F i*G (k-i))*S*S-conv c d k| ≤
      ((convN γ σ k+convN ρ (fun i ↦ δ i+σ i) k : ℕ) : ℝ) := by
  rw [conv,convN,convN,← sum_add_distrib,sum_mul,sum_mul]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have j : k-i ≤ k := Nat.sub_le _ _
  have a := hF i hi'
  have b := hG (k-i) j
  have u : |(c i : ℝ)| ≤ γ i := by exact_mod_cast hc i hi'
  have v : |(d (k-i) : ℝ)| ≤ δ (k-i) := by exact_mod_cast hd (k-i) j
  have w : |G (k-i)*S| ≤ δ (k-i)+σ (k-i) := by
    calc |G (k-i)*S| = |(d (k-i) : ℝ)+(G (k-i)*S-d (k-i))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add v b)
  calc |F i*G (k-i)*S*S-c i*d (k-i)| =
        |(c i : ℝ)*(G (k-i)*S-d (k-i))+(F i*S-c i)*(G (k-i)*S)| := by ring_nf
    _ ≤ |(c i : ℝ)| * |G (k-i)*S-d (k-i)| + |F i*S-c i| * |G (k-i)*S| := by
        rw [← abs_mul,← abs_mul]
        exact abs_add_le _ _
    _ ≤ _ := add_le_add (mul_le_mul u b (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul a w (abs_nonneg _) (Nat.cast_nonneg _))

/-! ## Dropping `p` bits -/

/-- Division of a shifted center. `v` is the place of the offset and `u` its place after the division. -/
theorem shift_div {v p u : ℕ} (hv : v = u+p) {z : ℤ} (h : 0 ≤ z+2^v) :
    (((z+2^v).toNat/2^p : ℕ) : ℤ) = z/2^p+2^u := by
  subst hv
  rw [Int.natCast_div,Int.toNat_of_nonneg h,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact Int.add_mul_ediv_right _ _ (pow_ne_zero _ (by norm_num))

/-- The size after the division. -/
theorem size_div {z : ℤ} {y : ℕ} (p : ℕ) (h : |z| ≤ y) : |z/2^p| ≤ ((y/2^p+2 : ℕ) : ℤ) := by
  have P : (0:ℤ) < 2^p := pow_pos (by norm_num) p
  have t : (y : ℤ) < 2^p*(((y/2^p : ℕ) : ℤ)+1) := by exact_mod_cast Nat.lt_mul_div_succ y (Nat.two_pow_pos p)
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [Nat.cast_add,Nat.cast_ofNat]
  generalize ((y/2^p : ℕ) : ℤ) = q at t ⊢
  generalize (2:ℤ)^p = T at P t ⊢
  refine abs_le.mpr ⟨(Int.le_ediv_iff_mul_le P).mpr (by linarith),?_⟩
  have l : z/T < q+1 := (Int.ediv_lt_iff_lt_mul P).mpr (by linarith)
  linarith

/-- A limb stays inside its width after the division, with room for two more. -/
theorem limb_div {w p x : ℕ} (hw : 2 ≤ w) (hp : 2 ≤ p) (h : x < 2^w) : x/2^p+2 < 2^w := by
  have a : x/2^p ≤ x/2^2 := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hp) (by norm_num)
  have b : 2^2 ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  omega

theorem round_real {T S z q Y y : ℝ} (P : 0 < S) (E : |T*S*S-z| ≤ Y) (u : q*S ≤ z) (v : z < q*S+S)
    (w : Y < y*S+S) : |T*S-q| ≤ y+2 := by
  obtain ⟨E₁,E₂⟩ := abs_le.mp E
  refine abs_le.mpr ⟨?_,?_⟩ <;> refine le_of_mul_le_mul_right ?_ P <;> linarith

/-- Two units cover both roundings: one for the center and one for the radius. -/
theorem round_error {T : ℝ} {z : ℤ} {Y : ℕ} (p : ℕ) (E : |T*2^p*2^p-z| ≤ (Y : ℝ)) :
    |T*2^p-((z/2^p : ℤ) : ℝ)| ≤ ((Y/2^p+2 : ℕ) : ℝ) := by
  have P : (0:ℤ) < 2^p := pow_pos (by norm_num) p
  have u : ((z/2^p : ℤ) : ℝ)*2^p ≤ z := by exact_mod_cast Int.ediv_mul_le z P.ne'
  have v : (z : ℝ) < ((z/2^p : ℤ) : ℝ)*2^p+2^p := by
    have t := Int.lt_ediv_add_one_mul_self z P
    rw [add_mul,one_mul] at t
    exact_mod_cast t
  have w : (Y : ℝ) < ((Y/2^p : ℕ) : ℝ)*2^p+2^p := by
    have t := Nat.lt_mul_div_succ Y (Nat.two_pow_pos p)
    rw [mul_add,mul_one,mul_comm] at t
    exact_mod_cast t
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact round_real (pow_pos (by norm_num) p) E u v w

end Domino.Motif.Eight.Arith.Pack

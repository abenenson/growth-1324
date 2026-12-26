module

public import Growth1324.Lower.Staircase.LocalShuffles

/-! # Variable-size transfer and a uniform bound below the growth radius

Sum over any finite set of allowed sizes. The number of iterations counts
cells, while the exponent of z counts vertices. At fixed starting shape the
geometric majorant costs only one factor per cell, independently of the cutoff.
-/
@[expose] public section
namespace Domino.Transfer
open Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

/-- Functions on the disjoint union of finite shape spaces. -/
abbrev Vector := (m : ℕ) → Cell m false → ℝ

variable (z : ℝ) (s : Finset ℕ)

/-- One application of the local weighted shuffle matrix. -/
def step (f : Vector) : Vector :=
  fun _ p ↦ ∑ k ∈ s, z^k * ∑ q : Cell k false, (multiplicity p q : ℝ) * f k q

/-- Sum over lists of h independent cell sizes. -/
def lists : ℕ → (List ℕ → ℝ) → ℝ
  | 0, f => f []
  | h+1, f => ∑ k ∈ s, z^k * lists h (fun ks ↦ f (k :: ks))

private theorem distribute {ι : Type} [Fintype ι] (a : ι → ℝ)
    (f : ι → List ℕ → ℝ) (h : ℕ) :
    lists z s h (fun ks ↦ ∑ i, a i * f i ks) =
      ∑ i, a i * lists z s h (f i) := by
  induction h generalizing f with
  | zero => simp [lists]
  | succ h ih =>
    simp only [lists, mul_sum]
    rw [sum_comm (s := univ) (t := s)]
    apply sum_congr rfl
    intro k _
    rw [ih (fun i ks ↦ f i (k::ks)), mul_sum]
    exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem expand (h m : ℕ) (p : Cell m false) :
    (step z s)^[h] 1 m p = lists z s h (fun ks ↦ (paths ks p : ℝ)) := by
  induction h generalizing m with
  | zero => simp [lists, paths]
  | succ h ih =>
    rw [Function.iterate_succ_apply', step, lists]
    apply sum_congr rfl
    intro k _
    simp only [paths, Nat.cast_sum, Nat.cast_mul, ih]
    rw [distribute z s (fun q : Cell k false ↦ (multiplicity p q : ℝ))
      (fun q ks ↦ (paths ks q : ℝ))]

variable {z s}

private theorem geometric (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1)
    (s : Finset ℕ) (h : ℕ) (C : ℝ) (hc : 0 ≤ C) (f : List ℕ → ℝ)
    (hf : ∀ sizes, f sizes ≤ C * stanleyWilf1324 ^ sizes.sum) :
    lists z s h f ≤ C * ((1-stanleyWilf1324*z)⁻¹)^h := by
  induction h generalizing C f with
  | zero => simpa [lists] using hf []
  | succ h ih =>
    have hn := mul_nonneg growth_pos.le hz
    have hgeom := (summable_geometric_of_lt_one hn hl).sum_le_tsum s
      (fun i _ ↦ pow_nonneg hn i)
    rw [tsum_geometric_of_lt_one hn hl] at hgeom
    have hpos := inv_nonneg.mpr (sub_nonneg.mpr hl.le)
    rw [lists, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc (pow_nonneg hpos h)))
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have hh := ih (C*stanleyWilf1324^k) (mul_nonneg hc (pow_nonneg growth_pos.le _))
      (fun ks ↦ f (k::ks)) (fun ks ↦ by
        simpa only [List.sum_cons, pow_add, mul_assoc] using hf (k::ks))
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hz k)).trans_eq ?_
    rw [mul_pow]
    ring

/-- Arbitrarily many variable-size cells, with a fixed first shape. -/
theorem uniform_bound (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1)
    (s : Finset ℕ) (h m : ℕ) (p : Cell m false) :
    (step z s)^[h] 1 m p ≤ stanleyWilf1324^m * ((1-stanleyWilf1324*z)⁻¹)^h := by
  rw [expand]
  apply geometric hz hl _ _ _ (pow_nonneg growth_pos.le _)
  intro ks
  rw [← pow_add]
  have hh : paths ks p ≤ tilings (m::ks) :=
    single_le_sum (f := fun q ↦ paths ks q) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)
  have hc : paths ks p ≤ avCount (m+ks.sum) := hh.trans (tilings_le _)
  exact (Nat.cast_le.mpr hc).trans (avCount_le_pow _)


private theorem scaled (hz : 0 ≤ z) {a : ℝ} {f g : Vector}
    (h : ∀ m ∈ s, ∀ p, a*f m p ≤ g m p) (d : ℕ) :
    ∀ m ∈ s, ∀ p, a * (step z s)^[d] f m p ≤ (step z s)^[d] g m p := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro m _ p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mul_left_comm, mul_sum]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz k)
    apply sum_le_sum
    intro q _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih k hk q) (Nat.cast_nonneg _)

/-- A nonnegative lower eigenvalue test for any fixed transfer power.
The bound on the trial vector may depend on the finite cutoff. -/
theorem rate (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1) (s : Finset ℕ)
    (d : ℕ) (f : Vector) {a C : ℝ} (ha : 0 ≤ a) (hc : 0 < C)
    (cap : ∀ m ∈ s, ∀ p, f m p ≤ C)
    (seed : ∃ m ∈ s, ∃ p, 0 < f m p)
    (trial : ∀ m ∈ s, ∀ p, a * f m p ≤ (step z s)^[d] f m p) :
    a ≤ ((1-stanleyWilf1324*z)⁻¹)^d := by
  obtain ⟨m,hm,p,hp⟩ := seed
  have hpos := inv_pos.mpr (sub_pos.mpr hl)
  apply remove_boundary (C := C * stanleyWilf1324^m / f m p) (pow_pos hpos _)
  intro r
  have repeat_step : a^r * f m p ≤ (step z s)^[d*r] f m p := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, Nat.mul_succ, Function.iterate_add_apply]
      exact (mul_le_mul_of_nonneg_left ih ha).trans (scaled hz trial (d*r) m hm p)
  have sc := scaled hz (s := s) (a := C⁻¹) (f := f) (g := 1)
    (fun i hi q ↦ (inv_mul_le_iff₀ hc).mpr (by simpa using cap i hi q)) (d*r) m hm p
  rw [inv_mul_le_iff₀ hc] at sc
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, ← pow_mul, mul_assoc C]
  exact repeat_step.trans (sc.trans (mul_le_mul_of_nonneg_left
    (uniform_bound hz hl s (d*r) m p) hc.le))

variable (z s)

/-- Sum over all possible middle cells between two prescribed shapes. -/
def connector {m k : ℕ} (p : Cell m false) (q : Cell k false) : ℝ :=
  ∑ l ∈ s, z^l * ∑ t : Cell l false, (multiplicity p t : ℝ) * multiplicity t q

/-- Total weight of a single domino with weights on its two sides. -/
def mass (u v : Vector) :=
  ∑ m ∈ s, z^m * ∑ p : Cell m false, u m p * step z s v m p

theorem two (f : Vector) (m : ℕ) (p : Cell m false) :
    step z s (step z s f) m p =
      ∑ k ∈ s, z^k * ∑ q : Cell k false, connector z s p q * f k q := by
  simp only [step, connector, mul_sum, sum_mul]
  conv_lhs =>
    arg 2
    ext l
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_lhs =>
    arg 2
    ext l
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro t _
  ring


variable {z s} {u v : Vector}

theorem step_nn (hz : 0 ≤ z) (hv : ∀ m ∈ s, ∀ p, 0 ≤ v m p)
    (k : ℕ) (q : Cell k false) : 0 ≤ step z s v k q :=
  sum_nonneg fun _ hi ↦ mul_nonneg (pow_nonneg hz _) (sum_nonneg fun p _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hv _ hi p))

/-- A separable minorant of the connector gives a three-step trial.
The orientation is important. The terminal side of the current domino
pairs with the initial side of the next one. -/
theorem three (hz : 0 ≤ z) (hv : ∀ m ∈ s, ∀ p, 0 ≤ v m p)
    (link : ∀ m ∈ s, ∀ k ∈ s, ∀ p q, v m p * u k q ≤ connector z s p q)
    (m : ℕ) (hm : m ∈ s) (p : Cell m false) :
    mass z s u v * v m p ≤ (step z s)^[3] v m p := by
  change _ ≤ step z s (step z s (step z s v)) m p
  rw [two, mass, sum_mul]
  apply sum_le_sum
  intro k hk
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  apply sum_le_sum
  intro q _
  rw [mul_comm _ (v m p), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (link m hm k hk p q) (step_nn hz hv _ _)

/-- Each product of the two trial weights is bounded above by the middle-cell sum
through the same finite set of sizes. -/
structure Factors (z : ℝ) where
  sizes : Finset ℕ
  left : Vector
  right : Vector
  ln : ∀ m ∈ sizes, ∀ p, 0 ≤ left m p
  rn : ∀ m ∈ sizes, ∀ p, 0 ≤ right m p
  link : ∀ m ∈ sizes, ∀ k ∈ sizes, ∀ p q, right m p * left k q ≤ connector z sizes p q

def Factors.value (f : Factors z) := mass z f.sizes f.left f.right

/-- Below the reciprocal growth rate every such minorant satisfies the
same bound, with no dependence on the number of vertices or shapes. -/
theorem Factors.bound (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1) (f : Factors z) :
    f.value ≤ ((1-stanleyWilf1324*z)⁻¹)^3 := by
  have hpos := inv_pos.mpr (sub_pos.mpr hl)
  by_cases seed : ∃ m ∈ f.sizes, ∃ p, 0 < f.right m p
  · let C := 1 + ∑ k ∈ f.sizes, ∑ q, f.right k q
    have hn : ∀ k ∈ f.sizes, 0 ≤ ∑ q, f.right k q :=
      fun k hk ↦ sum_nonneg (fun q _ ↦ f.rn k hk q)
    have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg hn)
    have hm : 0 ≤ f.value :=
      sum_nonneg fun k hk ↦ mul_nonneg (pow_nonneg hz k) (sum_nonneg fun q _ ↦
        mul_nonneg (f.ln k hk q) (step_nn hz f.rn _ _))
    apply rate hz hl f.sizes 3 f.right hm hc _ seed (three hz f.rn f.link)
    intro m hm p
    have v := single_le_sum (f := f.right m) (fun q _ ↦ f.rn m hm q) (mem_univ p)
    exact v.trans ((single_le_sum hn hm).trans (le_add_of_nonneg_left zero_le_one))
  push Not at seed
  have he (k : ℕ) (hk : k ∈ f.sizes) (q : Cell k false) :
      f.right k q = 0 := le_antisymm (seed k hk q) (f.rn k hk q)
  have hstep (k : ℕ) (q : Cell k false) : step z f.sizes f.right k q = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [he i hi]
  simp only [Factors.value, mass, hstep, mul_zero, sum_const_zero]
  exact (pow_pos hpos _).le

/-- Unbounded finite weighted domino sums certify the ordinary growth rate. -/
theorem lower {g : ℝ} (hg : 0 < g)
    (unbounded : ∀ C : ℝ, ∃ f : Factors g⁻¹, C < f.value) :
    g ≤ stanleyWilf1324 := by
  by_contra! h
  have hl : stanleyWilf1324 * g⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hg]
  obtain ⟨f,hf⟩ := unbounded (((1-stanleyWilf1324*g⁻¹)⁻¹)^3)
  exact hf.not_ge (f.bound (inv_nonneg.mpr hg.le) hl)

end
end Domino.Transfer

module

public import Growth1324.Lower.Finite.Matching.Transport.CentredPayoff

/-! # The eighty sites in the local renewal

The Taylor comparison works directly on each unnormalized exponential.
After summation only the weighted linear term needs to vanish.
-/
@[expose] public section
namespace Domino.Transport.Gibbs
open Set Real Finset
noncomputable section

def site (i : Fin 80) : ℝ := ((i.val:ℝ)-14)/20

def discount (y : ℝ) := price*(H y-65/100000) - price^2/(2*γ)

def allowance : ℝ := price*(65/100000-loss-(1000/1472)*(1/40)^2)

theorem nearest {s : ℝ} (hs : s ∈ scores) :
    ∃ i : Fin 80, |s - site i| ≤ 1/40 := by
  have hx : 20*s+14 ∈ Icc (0:ℝ) (79:ℕ) := by
    push_cast
    constructor <;> linarith only [hs.1,hs.2]
  obtain ⟨i,hi,a,b⟩ := adjacent (by decide : 0 < 79) hx
  rcases le_total (20*s+14) ((i:ℝ)+1/2) with h|h
  · refine ⟨⟨i,by omega⟩,?_⟩
    rw [site,abs_le]
    constructor <;> dsimp <;> linarith
  · refine ⟨⟨i+1,by omega⟩,?_⟩
    rw [site,abs_le]
    simp only [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

theorem small_exp {t : ℝ} (h : |t| ≤ 21/3200) : exp t ≤ exp allowance + t := by
  have hq : t^2 ≤ (21/3200:ℝ)^2 := by
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 21/3200)]
    exact h
  have hcube : |t|^3 ≤ 21/3200*t^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have e := (abs_le.mp (Real.exp_bound (h.trans (by norm_num)) (by decide : 0 < 3))).2
  norm_num [sum_range_succ,Nat.factorial] at e
  have hcost : (21/3200:ℝ)^2 * (1/2+(21/3200)*(4/18)) ≤ allowance := by
    norm_num [allowance,price,loss]
  linarith only [e,hcube,hq,hcost,Real.add_one_le_exp allowance]

theorem compare_site {d : ℝ} (y : ℝ) (hd : |d| ≤ 1/40) :
    exp (discount (y+d)) * exp allowance ≤
      exp (reward y) * (exp allowance + price*d*response y) := by
  have hsq : d^2 ≤ (1/40:ℝ)^2 := by
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 1/40)]
    exact hd
  have h : discount (y+d) + allowance ≤ reward y + price*d*response y := by
    unfold discount reward allowance price
    linarith only [smooth y d,hsq]
  have hr : |response y| ≤ 5/4 := by
    rw [abs_le]
    constructor <;> linarith only [(optimal y).1.1,(optimal y).1.2]
  have hb : |price*d*response y| ≤ 21/3200 := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg price)) hr
      (abs_nonneg _) (by positivity)).trans ?_
    norm_num [price]
  rw [← exp_add]
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_left (small_exp hb) (exp_pos _).le

variable {ι : Type} [Fintype ι] (m X : ι → ℝ)

def raw (s : ℝ) (i : ι) := m i * exp (reward (X i-s))
def total (s : ℝ) := ∑ i, raw m X s i
def moment (s : ℝ) := ∑ i, raw m X s i * response (X i-s)
def bill (a : Fin 80) := ∑ i, m i * exp (discount (X i-site a))

omit [Fintype ι] in
theorem raw_nonneg (nn : ∀ i, 0 ≤ m i) (s : ℝ) (i : ι) : 0 ≤ raw m X s i :=
  mul_nonneg (nn i) (exp_pos _).le

/-- Center the tilted measure directly, including the all-zero case. -/
theorem center (nn : ∀ i, 0 ≤ m i) (hx : ∀ i, X i ∈ scores) :
    ∃ s ∈ scores, moment m X s = 0 := by
  have hh := continuous_H
  have hu := continuous_response
  have hp : Continuous (moment m X) := by
    unfold moment raw reward
    fun_prop
  have a : 0 ≤ moment m X (-(7/10)) := by
    refine sum_nonneg fun i _ ↦ mul_nonneg (raw_nonneg m X nn _ i) ?_
    exact response_zero.symm.trans_le (monotone (sub_nonneg.mpr (hx i).1))
  have b : moment m X (13/4) ≤ 0 := by
    refine sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (raw_nonneg m X nn _ i) ?_
    exact (monotone (sub_nonpos.mpr (hx i).2)).trans_eq response_zero
  exact intermediate_value_Icc' (by norm_num : -(7/10:ℝ) ≤ 13/4) hp.continuousOn ⟨b,a⟩

theorem nearby (nn : ∀ i, 0 ≤ m i) {s : ℝ} (hs : s ∈ scores)
    (h : moment m X s = 0) : ∃ a, bill m X a ≤ total m X s := by
  obtain ⟨a,ha⟩ := nearest hs
  let d := s-site a
  have g (i : ι) : m i * exp (discount (X i-site a)) * exp allowance ≤
      raw m X s i * exp allowance + price*d*(raw m X s i*response (X i-s)) := by
    have t := mul_le_mul_of_nonneg_left (compare_site (X i-s) ha) (nn i)
    rw [show X i-s+(s-site a) = X i-site a by ring] at t
    unfold raw d
    linarith only [t]
  refine ⟨a,le_of_mul_le_mul_right ?_ (exp_pos allowance)⟩
  have t := sum_le_sum (s := univ) (fun i _ ↦ g i)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum] at t
  unfold moment at h
  rw [h,mul_zero,add_zero] at t
  exact t

/-- Transfer all eighty scalar tests to the centered exponential payment. -/
theorem renewal {Z R : ℝ} (nn : ∀ i, 0 ≤ m i) (hx : ∀ i, X i ∈ scores)
    (tests : ∀ a, Z ≤ 2*R + bill m X a) :
    ∃ s ∈ scores, moment m X s = 0 ∧ Z ≤ 2*R + total m X s := by
  obtain ⟨s,hs,h⟩ := center m X nn hx
  obtain ⟨a,ha⟩ := nearby m X nn hs h
  exact ⟨s,hs,h,(tests a).trans (add_le_add le_rfl ha)⟩

end
end Domino.Transport.Gibbs

module

public import Growth1324.Lower.Finite.Matching.Transport.EntropyChord
public import Growth1324.Lower.Finite.Matching.Transport.TwoPointReduction
public import Mathlib.Algebra.BigOperators.Field

/-! # Explicit coupling payoff for a common finite population

The population may retain histories, destinations and rounding coins.
Only its centered class and two score coordinates enter the joint payoff.
The projection uses the exact rational direction of the price tables.
-/
@[expose] public section
namespace Domino.Transport
open Real Finset
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Independent draws from a common population. -/
def twice (p : ι → ℝ) (f : ι → ι → ℝ) := avg p fun i ↦ avg p (f i)

def project (x y : ℝ) := 98197/100000*x + 189/1000*y
def coeff (u : ℝ) := 3888/10000 - 26/1000*u + 125/10000*u^2
def penalty (u : ℝ) := u^2*coeff u

def γ : ℝ := 118/100
def price : ℝ := 21/100

variable (p u x y : ι → ℝ)

def second := avg p fun i ↦ u i ^ 2
def corr := avg p fun i ↦ project (x i) (y i) * u i
def debit := avg p fun i ↦ penalty (u i)

def density (c : ℝ) (i j : ι) := 1+c*u i*u j
def income (c : ℝ) :=
  twice p fun i j ↦ density u c i j * (x i*x j + y i*y j)
def entropy (c : ℝ) :=
  twice p fun i j ↦ density u c i j * log (density u c i j)
def payoff (c : ℝ) := income p u x y c - entropy p u c

/-- Size bias by squared class, used only with positive second moment. -/
def biased (i : ι) := p i * u i ^ 2 / second p u

private theorem linear (f g : ι → ι → ℝ) (c : ℝ) :
    twice p (fun i j ↦ c*f i j+g i j) = c*twice p f + twice p g := by
  simp only [twice,avg,mul_add,mul_left_comm (p _) c,← mul_sum,sum_add_distrib]

private theorem product (f : ι → ℝ) :
    twice p (fun i j ↦ f i*f j) = (avg p f)^2 := by
  rw [twice,avg,avg,sq,sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [avg,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem coordinate (f : ι → ℝ) (c : ℝ) :
    twice p (fun i j ↦ density u c i j * (f i*f j)) =
      c*(avg p fun i ↦ f i*u i)^2 + (avg p f)^2 := by
  have eq (i j : ι) : density u c i j * (f i*f j) = c*(f i*u i*(f j*u j))+f i*f j := by
    unfold density
    ring
  simp only [eq]
  rw [linear p (fun i j ↦ f i*u i*(f j*u j)) (fun i j ↦ f i*f j) c,
    product p (fun i ↦ f i*u i),product p f]

theorem projection (r s : ℝ) : project r s ^ 2 ≤ r^2+s^2 := by
  unfold project
  nlinarith only [sq_nonneg (18900*r-98197*s),sq_nonneg r,sq_nonneg s]

theorem score_lower (c : ℝ) (hc : 0 ≤ c) :
    c * corr p u x y ^ 2 ≤ income p u x y c := by
  have hc' : corr p u x y =
      project (avg p fun i ↦ x i*u i) (avg p fun i ↦ y i*u i) := by
    unfold corr project avg
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have eq : income p u x y c =
      twice p (fun i j ↦ density u c i j * (x i*x j)) +
      twice p (fun i j ↦ density u c i j * (y i*y j)) := by
    simp only [income,twice,avg,mul_add,sum_add_distrib]
  rw [eq,coordinate,coordinate,hc']
  refine (mul_le_mul_of_nonneg_left (projection _ _) hc).trans ?_
  linarith only [sq_nonneg (avg p x),sq_nonneg (avg p y)]

theorem biased_total (hv : 0 < second p u) : ∑ i, biased p u i = 1 := by
  unfold biased
  rw [← sum_div]
  exact div_self hv.ne'

theorem biased_cost (hv : 0 < second p u) :
    second p u * avg (biased p u) (fun i ↦ coeff (u i)) = debit p u := by
  rw [avg,mul_sum,debit,avg]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold penalty biased
  field_simp

theorem entropy_eq (center : avg p u = 0) (hv : 0 < second p u) (c : ℝ) :
    entropy p u c = (second p u)^2 * twice (biased p u) (fun i j ↦ kernel c (u i) (u j)) := by
  let F := fun i j ↦ u i^2*u j^2 * kernel c (u i) (u j)
  have eq (i j : ι) : density u c i j * log (density u c i j) = c*(u i*u j)+F i j := by
    rw [density,cost,mul_assoc c]
  unfold entropy
  simp only [eq]
  rw [linear p (fun i j ↦ u i*u j) F c,product,center,zero_pow (by decide),mul_zero,zero_add]
  unfold twice avg
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold F biased
  field_simp

/-- The two endpoint price functions used by the interval reduction. -/
def intercept (L H : ι → ℝ) (i : ι) := (5*L i+3*H i)/8
def gradient (L H : ι → ℝ) (i : ι) := (H i-L i)/2

def corners (L H : ι → ℝ) (c z : ℝ) :=
  Pairs (entry u (intercept L H) (gradient L H) (fun i ↦ z-coeff (u i)) (c*z^2) γ)

theorem gamma_pos : 0 < γ := by norm_num [γ]

/-- Apply the interval tests to the population weighted by the square of
its class. All score coordinates remain inside the payoff. -/
theorem band (nn : ∀ i, 0 ≤ p i) (center : avg p u = 0) (hv : 0 < second p u)
    (bounds : ∀ i, -(3/4) ≤ u i ∧ u i ≤ 5/4)
    (c l h : ℝ) (hc : 0 ≤ c) (small : c < 16/15)
    (lo : l ≤ corr p u x y / second p u) (hi : corr p u x y / second p u ≤ h)
    (L H : ι → ℝ) (left : ∀ i, kernel c (u i) (-(3/4)) ≤ L i)
    (right : ∀ i, kernel c (u i) (5/4) ≤ H i)
    (pl : corners u L H c l) (ph : corners u L H c h) :
    γ*(corr p u x y - debit p u)^2 ≤ payoff p u x y c := by
  let z := corr p u x y / second p u
  let q := biased p u
  have nq (i : ι) : 0 ≤ q i := div_nonneg (mul_nonneg (nn i) (sq_nonneg _)) hv.le
  have hγ : c ≤ γ := by unfold γ; linarith only [small]
  have val := interval q nq (biased_total p u hv) u (intercept L H) (gradient L H)
    (fun i ↦ coeff (u i)) l h z γ c gamma_pos.le hγ lo hi pl ph
  have pay : γ*(z-avg q (fun i ↦ coeff (u i)))^2 ≤
      c*z^2 - twice q (fun i j ↦ kernel c (u i) (u j)) := by
    refine val.trans (sub_le_sub_left ?_ _)
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (nq i)
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (affine hc small (bounds i) (bounds j) (left i) (right i)) (nq j)
  have inc := score_lower p u x y c hc
  rw [payoff,entropy_eq p u center hv]
  refine le_trans ?_ (sub_le_sub_right inc _)
  have corr' : second p u * z = corr p u x y := mul_div_cancel₀ _ hv.ne'
  have debit' : second p u * avg q (fun i ↦ coeff (u i)) = debit p u :=
    biased_cost p u hv
  rw [← corr',← debit']
  unfold q at *
  linarith only [mul_le_mul_of_nonneg_left pay (sq_nonneg (second p u))]

theorem coeff_lower (t : ℝ) : 37/100 ≤ coeff t := by
  unfold coeff
  nlinarith only [sq_nonneg (t-26/25)]

theorem debit_lower (nn : ∀ i, 0 ≤ p i) : 37/100 * second p u ≤ debit p u := by
  rw [second,debit,avg,avg,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [penalty,mul_comm (37/100),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (coeff_lower _) (sq_nonneg _)) (nn i)

theorem independence : 0 ≤ payoff p u x y 0 := by
  have h := score_lower p u x y 0 le_rfl
  simpa [payoff,entropy,twice,avg,density] using h

/-- Completion of the square for the linear price used in the renewal. -/
theorem price_bound (b : ℝ) : 2*price*b - price^2/γ ≤ γ*b^2 := by
  have h := sq_nonneg (γ*b-price)
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ gamma_pos]
  linarith only [h]

omit [Fintype ι] in
/-- Inequality transfer along the class map, with repeated classes allowed. -/
theorem pull {κ : Type} (U L H : κ → ℝ) (map : ι → κ) {c z : ℝ}
    (h : corners U L H c z) :
    corners (U ∘ map) (L ∘ map) (H ∘ map) c z :=
  ⟨fun i ↦ h.1 (map i),fun i j ↦ h.2 (map i) (map j)⟩

/-- A chord certificate for every ratio in `[37/100, 527/100]`. -/
def Cover {κ : Type} (U : κ → ℝ) : Prop :=
  ∀ z : ℝ, 37/100 ≤ z → z ≤ 527/100 →
    ∃ (c l h : ℝ) (L H : κ → ℝ), 0 ≤ c ∧ c < 16/15 ∧ l ≤ z ∧ z ≤ h ∧
      (∀ i, kernel c (U i) (-(3/4)) ≤ L i) ∧ (∀ i, kernel c (U i) (5/4) ≤ H i) ∧
      corners U L H c l ∧ corners U L H c h

/-- A single multiplier suffices for all pairs of draws in the population.
The independent choice covers zero variance as well as small correlations. -/
theorem transport {κ : Type} (U : κ → ℝ) (map : ι → κ)
    (bounds : ∀ k, -(3/4) ≤ U k ∧ U k ≤ 5/4) (cover : Cover U)
    (nn : ∀ i, 0 ≤ p i) (center : avg p (U ∘ map) = 0)
    (ratio : corr p (U ∘ map) x y ≤ 527/100*second p (U ∘ map)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧
      2*price*(corr p (U ∘ map) x y - debit p (U ∘ map)) - price^2/γ ≤
        payoff p (U ∘ map) x y c := by
  let v := U ∘ map
  rcases le_or_gt (corr p v x y) (37/100 * second p v) with small|large
  · refine ⟨0,le_rfl,by norm_num,le_trans ?_ (independence p v x y)⟩
    have low := small.trans (debit_lower p v nn)
    unfold price γ
    linarith only [low]
  have hv : 0 < second p v := by
    change corr p v x y ≤ 527/100 * second p v at ratio
    linarith only [large,ratio]
  obtain ⟨c,l,h,L,H,hc,hm,hl,hh,left,right,pl,ph⟩ :=
    cover _ ((le_div_iff₀ hv).mpr large.le) ((div_le_iff₀ hv).mpr ratio)
  exact ⟨c,hc,hm,(price_bound _).trans
    (band p v x y nn center hv (fun i ↦ bounds (map i)) c l h hc hm hl hh
      (L ∘ map) (H ∘ map) (fun i ↦ left (map i)) (fun i ↦ right (map i))
      (pull U L H map pl) (pull U L H map ph))⟩

end
end Domino.Transport

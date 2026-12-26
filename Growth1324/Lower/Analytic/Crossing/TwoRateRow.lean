module

public import Growth1324.Lower.Analytic.Endpoint.SimpleSite
public import Growth1324.Lower.Law.Context.OpenAncestors
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A signed two-rate row with its promoted predecessor -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

open Finset Checker.Direct.Cuts

/-- Put a rate on the logarithmic scale relative to a common positive base. -/
def relLog (E x : ℝ) := Real.log (x/E)

/-- Exact per-row grouping. The middle coefficient has no a priori sign. -/
theorem signed_log_row (a : Rates) (u : Forest) {E : ℝ} (hE : 0 < E) (P Q : ℝ) :
    a.toll u * P + a.adjust u * Q =
      Q * relLog E (a.r u) + (P-Q) * relLog E (a.T u) -
        P * relLog E (a.T (promote u)) := by
  have l := (a.pos u).ne'
  have r := (a.pos (promote u)).ne'
  have s := (a.rp u).ne'
  rw [Rates.toll,Rates.adjust,Real.log_div l r,Real.log_div s l]
  unfold relLog
  rw [Real.log_div s hE.ne',Real.log_div l hE.ne',Real.log_div r hE.ne']
  ring

/-- A lower bound on a product when both signs are unknown. -/
def debit8 (a da b db : ℝ) := a*b - (|a| * db + da*(|b|+db))

theorem debit8_le {x a da y b db : ℝ} (hx : |x-a| ≤ da) (hy : |y-b| ≤ db) :
    debit8 a da b db ≤ x*y := by
  have ey : |y| ≤ |b|+db := by
    calc
      _ = |b+(y-b)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hy)
  have m := mul_le_mul hx ey (abs_nonneg _) ((abs_nonneg _).trans hx)
  have n := mul_le_mul_of_nonneg_left hy (abs_nonneg a)
  rw [← abs_mul] at m n
  unfold debit8
  linarith only [(abs_le.mp m).1,(abs_le.mp n).1]

/-- Widths after each vertex, excluding the initial gap. -/
def widths8 (u : Forest) := ((Context.gaps u ++ [u]).drop 1).map nodes

theorem chain_codes :
    widths8 (node twig nil) = [0,0,3] ∧ promote (node twig nil) = twig ∧
    widths8 twig = [0,2] := by
  exact ⟨rfl,rfl,rfl⟩

/-- Signed four-term expansion, valid on either side of a unit rate ratio. -/
theorem short_log {x q : ℝ} (small : |x| ≤ 1/500)
    (eq : q = (1+x)/(1-x)) :
    |Real.log q - 2 * (∑ i ∈ range 4, x^(2*i+1)/(2*(i:ℝ)+1))| ≤ 1/10^23 := by
  have a := Real.sum_range_sub_log_div_le (show |x| < 1 by linarith) 4
  have sq : x^2 ≤ (1/500:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) small 2
  have h : 0 < 1-x^2 := by linarith
  have b : |x|^(2*4+1)/(1-x^2) ≤ 1/(2*10^23) := by
    rw [div_le_iff₀ h]
    exact (pow_le_pow_left₀ (abs_nonneg x) small 9).trans (by linarith only [sq])
  rw [eq,abs_le]
  constructor <;> linarith only [(abs_le.mp (a.trans b)).1,(abs_le.mp (a.trans b)).2]

/-- Opposite signs on the adjustment and promotion of the same depth-one label. -/
theorem chain_logs :
    |Real.log (14058645230740000 / 14060974611200000) +
      16567652609968581 / 10^20| ≤ 1/10^20 ∧
    |Real.log (14060974611200000 / 14020652449510000) -
      287178441012113499 / 10^20| ≤ 1/10^20 := by
  constructor
  · have h := short_log (x := (14058645230740000-14060974611200000) /
        (14058645230740000+14060974611200000)) (q := 14058645230740000/14060974611200000)
        (by norm_num) (by norm_num)
    rw [abs_le] at h ⊢
    norm_num [sum_range_succ] at h ⊢
    constructor <;> linarith only [h.1,h.2]
  have h := short_log (x := (14060974611200000-14020652449510000) /
      (14060974611200000+14020652449510000)) (q := 14060974611200000/14020652449510000)
      (by norm_num) (by norm_num)
  rw [abs_le] at h ⊢
  norm_num [sum_range_succ] at h ⊢
  constructor <;> linarith only [h.1,h.2]

/-- A complete lower payment for this row from its two enclosed event derivatives. -/
theorem chain_floor (a : Rates)
    (r : a.r (node twig nil) = 14058645230740000 / 10^16)
    (t : a.T (node twig nil) = 14060974611200000 / 10^16)
    (prev : a.T twig = 14020652449510000 / 10^16)
    {P Q p₀ q₀ dp dq : ℝ} (hp : |P-p₀| ≤ dp) (hq : |Q-q₀| ≤ dq) :
    debit8 (287178441012113499 / 10^20) (1/10^20) p₀ dp +
      debit8 (-16567652609968581 / 10^20) (1/10^20) q₀ dq ≤
      a.toll (node twig nil) * P + a.adjust (node twig nil) * Q := by
  rw [Rates.toll,Rates.adjust,chain_codes.2.1,r,t,prev,div_div_div_cancel_right₀ (by norm_num),
    div_div_div_cancel_right₀ (by norm_num)]
  apply add_le_add (debit8_le chain_logs.2 hp)
  apply debit8_le _ hq
  rw [neg_div,sub_neg_eq_add]
  exact chain_logs.1

end
end Domino.Motif.Eight

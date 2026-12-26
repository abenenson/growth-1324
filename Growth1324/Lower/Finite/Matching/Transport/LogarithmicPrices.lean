module

public import Growth1324.Lower.Finite.Matching.Transport.IntegerPrices
public import Growth1324.Lower.Finite.Matching.Transport.FinitePopulation
public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound

/-! # From integer exponential upper bounds to the logarithmic prices -/
@[expose] public section
namespace Domino.Transport.Grid
open Checker Real
noncomputable section

def value (i : Fin 65) : ℝ := ((i.val:ℝ) - 24)/32
def low (ps : Prices) (i : Fin 65) : ℝ := ((pair ps i).1:ℝ)/K
def high (ps : Prices) (i : Fin 65) : ℝ := ((pair ps i).2:ℝ)/K

private theorem log_upper {a s : ℤ} (ha : 0 < a)
    (hb : s.natAbs ≤ 320000000000000000) (he : (expGrid s:ℤ)*a ≤ (scale:ℤ)*M) :
    log ((a:ℝ)/M) ≤ -((s:ℝ)/scale) := by
  have hm : 0 < (M:ℝ) := by norm_num [M]
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have h : 0 < (a:ℝ)/M := div_pos (by exact_mod_cast ha) hm
  have g : (expGrid s:ℝ)*a ≤ (scale:ℝ)*M := by exact_mod_cast he
  rw [← Real.exp_le_exp,Real.exp_log h,Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (expGrid_sound s hb) h.le).trans ?_
  field_simp
  linarith only [g]

private theorem directed {l p : ℕ} {z : ℤ} (ha : 0 < M+(l:ℤ)*z) :
    -((argument l z p:ℝ)/scale)*(((M+(l:ℤ)*z:ℤ):ℝ)/M) ≤
      (l:ℝ)*z/M + (p:ℝ)/K*((z:ℝ)/1024)^2 := by
  have hk : 0 < K := by decide
  have h : 0 < (M+(l:ℤ)*z)*K*1024^2 := by positivity
  have d : -argument l z p * ((M+(l:ℤ)*z)*K*1024^2) ≤
      (scale:ℤ)*(M*p*z*z + (l:ℤ)*z*K*1024^2) := by
    rw [argument,neg_neg]
    exact Int.ediv_mul_le _ h.ne'
  have f : -(argument l z p:ℝ) * (((M+(l:ℤ)*z:ℤ):ℝ)*K*1024^2) ≤
      (scale:ℝ)*((M:ℝ)*p*z*z + (l:ℝ)*z*K*1024^2) := by exact_mod_cast d
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (M:ℝ) := by norm_num [M]
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  field_simp
  linarith only [f]

/-- A successful price comparison is sufficient at either chord endpoint. -/
theorem guard_sound {l p : ℕ} {z : ℤ} {u w : ℝ}
    (prod : u*w = (z:ℝ)/1024) (hg : guard l z p = true) :
    kernel ((l:ℝ)/10000) u w ≤ (p:ℝ)/K := by
  have e : (l:ℝ)/10000*u*w = (l:ℝ)*z/M := by
    rw [mul_assoc,prod]
    norm_num [M]
    ring
  by_cases zero : z = 0
  · simp [guard,zero] at hg
    have h : (5:ℝ)*l*l ≤ p := by exact_mod_cast hg
    rw [kernel,e,zero]
    norm_num [path,K]
    linarith only [h]
  simp only [guard,ite_eq_right zero,Bool.and_eq_true,decide_eq_true_eq] at hg
  have ha : 0 < (M:ℝ) := by norm_num [M]
  have he : ((M+(l:ℤ)*z:ℤ):ℝ)/M = 1 + (l:ℝ)*z/M := by
    push_cast
    rw [add_div, div_self ha.ne']
  have hu := log_upper hg.1.1 hg.1.2 hg.2
  have hd := directed (p := p) hg.1.1
  have hap : 0 < ((M+(l:ℤ)*z:ℤ):ℝ)/M := div_pos (by exact_mod_cast hg.1.1) ha
  have bound := (mul_le_mul_of_nonneg_right hu hap.le).trans hd
  rw [he,← e,mul_comm (log _),cost,← prod,mul_pow] at bound
  have hp : 0 < u^2*w^2 := by
    rw [← mul_pow,prod]
    exact sq_pos_of_ne_zero (div_ne_zero (by exact_mod_cast zero) (by norm_num))
  exact (le_of_mul_le_mul_left (by linarith only [bound]) hp)

/-- All 65 class values lie in the closed interval from −3/4 to 5/4. -/
theorem bounds (i : Fin 65) : -(3/4) ≤ value i ∧ value i ≤ 5/4 := by
  have h : (i.val:ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h' : (0:ℝ) ≤ i.val := by positivity
  unfold value
  constructor <;> linarith

end
end Domino.Transport.Grid

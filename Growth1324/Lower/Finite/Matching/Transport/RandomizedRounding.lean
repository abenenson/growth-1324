module

public import Growth1324.Lower.Finite.Matching.Transport.Optimizer
public import Growth1324.Lower.Finite.Matching.Transport.ScoreRange
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Adjacent randomized rounding with explicit mass and variance -/
@[expose] public section
namespace Domino.Transport
open Grid Set
noncomputable section

def loss : ℝ := (49/100)/4096

/-- The coin remains in the sample space even if its bias is zero or one. -/
structure Coin (y : ℝ) where
  left : Fin 65
  right : Fin 65
  t : ℝ
  ok : t ∈ Icc (0:ℝ) 1
  step : value right = value left + 1/32
  matchMean : response y = value left + t/32

/-- Includes the very top grid value by using the last full interval. -/
theorem adjacent {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) n) :
    ∃ i : ℕ, i < n ∧ (i:ℝ) ≤ x ∧ x ≤ (i:ℝ)+1 := by
  rcases lt_or_ge ⌊x⌋₊ n with h|h
  · exact ⟨_,h,Nat.floor_le hx.1,(Nat.lt_floor_add_one x).le⟩
  have e : (n:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
  have d : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  refine ⟨n-1,by omega,?_,?_⟩ <;> linarith only [d,e,Nat.floor_le hx.1,hx.2]

def coin (y : ℝ) : Coin y := by
  have boxY := (optimal y).1
  let x := 32*response y + 24
  have hx : x ∈ Icc (0:ℝ) (64:ℕ) := by
    unfold x
    push_cast
    constructor <;> linarith only [boxY.1,boxY.2]
  have e := adjacent (by decide : 0 < 64) hx
  let i := e.choose
  have hi : i < 64 := e.choose_spec.1
  refine ⟨⟨i,by omega⟩,⟨i+1,by omega⟩,x-i,?_,?_,?_⟩
  · exact ⟨sub_nonneg.mpr e.choose_spec.2.1,sub_le_iff_le_add'.mpr e.choose_spec.2.2⟩
  · simp only [value,Nat.cast_add,Nat.cast_one]
    ring
  · unfold value x
    ring

namespace Coin

variable {y : ℝ} (c : Coin y)

def weight (b : Bool) := if b then c.t else 1-c.t
def index (b : Bool) := if b then c.right else c.left
def U (b : Bool) := value (c.index b)

theorem nonneg (b : Bool) : 0 ≤ c.weight b := by
  cases b
  · exact sub_nonneg.mpr c.ok.2
  · exact c.ok.1

theorem mass : ∑ b, c.weight b = 1 := by
  simp [weight]

theorem mean : avg c.weight c.U = response y := by
  simp only [avg,Fintype.sum_bool,weight,U,index,↓reduceIte,Bool.false_eq_true,
    c.step,c.matchMean]
  ring

theorem variance : avg c.weight (fun b ↦ (c.U b - response y)^2) ≤ 1/4096 := by
  simp only [avg,Fintype.sum_bool,weight,U,index,↓reduceIte,Bool.false_eq_true,
    c.step,c.matchMean]
  linarith only [sq_nonneg (c.t - 1/2)]

theorem second_ge : (response y)^2 ≤ avg c.weight (fun b ↦ (c.U b)^2) := by
  have a := c.nonneg true
  have b := c.nonneg false
  have h : 0 ≤ c.t*(1-c.t) := mul_nonneg a b
  simp only [avg,Fintype.sum_bool,weight,U,index,↓reduceIte,Bool.false_eq_true,
    c.step,c.matchMean]
  linarith only [h]

theorem loss_bound :
    avg c.weight (fun b ↦ penalty (c.U b)) ≤ penalty (response y) + loss := by
  have h (b : Bool) :
      c.weight b * penalty (c.U b) ≤
        (penalty (response y)-derivP (response y)*response y)*c.weight b +
        derivP (response y)*(c.weight b*c.U b) +
        (49/100)*(c.weight b*(c.U b-response y)^2) := by
    have t := (both (optimal y).1 (show c.U b ∈ box from bounds _)).2
    have e := mul_le_mul_of_nonneg_right t (sq_nonneg (c.U b-response y))
    rw [correction (response y) (c.U b)]
    linarith only [mul_le_mul_of_nonneg_left e (c.nonneg b)]
  have g := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ h b)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,c.mass] at g
  have hm := c.mean
  have hv := c.variance
  unfold avg at hm hv ⊢
  unfold loss
  rw [hm] at g
  linarith only [g,hv]

theorem profit :
    H y - loss ≤ avg c.weight (fun b ↦ y*c.U b - penalty (c.U b)) := by
  rw [avg]
  simp only [mul_sub,mul_left_comm (weight _ _) y,Finset.sum_sub_distrib,← Finset.mul_sum]
  change H y - loss ≤ y * avg c.weight c.U - avg c.weight (fun b ↦ penalty (c.U b))
  rw [c.mean,H]
  linarith only [c.loss_bound]

end Coin
end
end Domino.Transport

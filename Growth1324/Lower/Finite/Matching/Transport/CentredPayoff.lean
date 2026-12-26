module

public import Growth1324.Lower.Finite.Matching.Transport.RandomizedRounding

/-! # Transport of a population with a draw-dependent centering site

The original population may include both the history and its current
draw. The two zero moments follow from centering conditional on the
history when the site is chosen using only the history.
-/
@[expose] public section
namespace Domino.Transport
open Finset Grid
noncomputable section

def reward (y : ℝ) := price*(H y-loss) - price^2/(2*γ)

variable {ι : Type} [Fintype ι] (p z : ι → ℝ)

def augmented (a : ι × Bool) := p a.1 * (coin (z a.1)).weight a.2
def classes (a : ι × Bool) := (coin (z a.1)).index a.2
def rounded := value ∘ classes z

def lift (f : ι → ℝ) (a : ι × Bool) := f a.1

theorem augmented_mass : ∑ a, augmented p z a = ∑ i, p i := by
  rw [Fintype.sum_prod_type]
  simp only [augmented,← mul_sum,Coin.mass,mul_one]

theorem split_draw (f : ι × Bool → ℝ) :
    avg (augmented p z) f = avg p (fun i ↦ avg (coin (z i)).weight (fun b ↦ f (i,b))) := by
  simp only [avg,Fintype.sum_prod_type,augmented,mul_assoc,mul_sum]

theorem augmented_mean :
    avg (augmented p z) (rounded z) = avg p (fun i ↦ response (z i)) := by
  rw [split_draw]
  exact congrArg (avg p) (funext fun i ↦ (coin (z i)).mean)

theorem centered_corr {x y s : ι → ℝ} (shift : ∀ i, project (x i) (y i) = z i + s i)
    (orth : avg p (fun i ↦ s i * response (z i)) = 0) :
    corr (augmented p z) (rounded z) (lift x) (lift y) =
      avg p (fun i ↦ z i * response (z i)) := by
  rw [corr,split_draw,← add_zero (avg p (fun i ↦ z i * response (z i))),← orth]
  unfold avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change p i * (∑ b, _ * (project (x i) (y i) * (coin (z i)).U b)) = _
  simp only [mul_left_comm (Coin.weight _ _) (project _ _),← mul_sum]
  rw [show (∑ b, (coin (z i)).weight b * (coin (z i)).U b) = _ from (coin (z i)).mean,
    shift]
  ring

theorem upper_ratio (nn : ∀ i, 0 ≤ p i) (hy : ∀ i, |z i| ≤ 79/20) :
    avg p (fun i ↦ z i * response (z i)) ≤
      527/100 * second (augmented p z) (rounded z) := by
  rw [second,split_draw,avg,avg,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (527/100:ℝ)]
  exact mul_le_mul_of_nonneg_left ((ratio_point (hy i)).2.trans
    (mul_le_mul_of_nonneg_left (coin (z i)).second_ge (by norm_num))) (nn i)

private theorem reward_bound (y : ℝ) :
    2*reward y ≤ 2*price*(y*response y - avg (coin y).weight
      (fun b ↦ penalty ((coin y).U b))) - price^2/γ := by
  have e := (coin y).loss_bound
  unfold reward H price γ
  linarith only [e]

theorem aggregate (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) :
    2*avg p (fun i ↦ reward (z i)) ≤
      2*price*(avg p (fun i ↦ z i * response (z i)) -
      debit (augmented p z) (rounded z)) - price^2/γ := by
  rw [debit,split_draw,avg,avg,avg, mul_sum,← sum_sub_distrib,mul_sum]
  rw [← one_mul (price^2/γ),← tot,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (reward_bound (z i)) (nn i)
  change 2*(p i*reward (z i)) ≤ 2*price*(p i*(z i*response (z i)) -
    p i*avg (coin (z i)).weight (fun b ↦ penalty ((coin (z i)).U b))) - p i*(price^2/γ)
  linarith only [h]

/-- Full linear payment including the loss and constant term. Both score
coordinates are retained and both draws include their own coin. -/
theorem rounded_payoff {x y s : ι → ℝ}
    (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (hx : ∀ i, project (x i) (y i) ∈ scores) (hs : ∀ i, s i ∈ scores)
    (shift : ∀ i, project (x i) (y i) = z i + s i)
    (mean : avg p (fun i ↦ response (z i)) = 0)
    (orth : avg p (fun i ↦ s i * response (z i)) = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧
      2*avg p (fun i ↦ reward (z i)) ≤
        payoff (augmented p z) (rounded z) (lift x) (lift y) c := by
  have hc := centered_corr p z shift orth
  have hy (i : ι) : |z i| ≤ 79/20 := by
    rw [abs_le]
    constructor <;> linarith only [shift i,(hx i).1,(hx i).2,(hs i).1,(hs i).2]
  have e := upper_ratio p z nn hy
  rw [← hc] at e
  obtain ⟨c,hn,hu,hc'⟩ := guaranteed (augmented p z) (lift x) (lift y) (classes z)
    (fun a ↦ mul_nonneg (nn a.1) ((coin (z a.1)).nonneg a.2))
    ((augmented_mean p z).trans mean) e
  refine ⟨c,hn,hu,le_trans ?_ hc'⟩
  have g := aggregate p z nn tot
  rw [← hc] at g
  exact g

end
end Domino.Transport

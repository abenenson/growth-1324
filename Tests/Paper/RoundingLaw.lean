import Tests.Paper.JointChoice
import Tests.Paper.JointGain

/-! # The law of the random grid point Q(y)

Section 4.4 describes Q(y) as a random point of the grid with the mean ψ(y) that takes only the two
grid values next to ψ(y), or only ψ(y) itself if this is a grid value. `IsRounding` states this for
the law of Q(y). In the library a `Coin y` makes the random choice. Here both have the same law, and
(47) follows with the law of the page. -/

namespace PaperLower
open Domino.Transport (Coin coin)
open Finset

/-- The law of Q(y) is the one of every `Coin y`: each function F on the grid has the same mean under
both. The function `c.index` gives the two grid points of c, and `c.weight` their probabilities. -/
theorem rounding_law {y : ℝ} {q : Fin 65 → ℝ} (h : IsRounding y q) (c : Coin y) (F : Fin 65 → ℝ) :
    ∑ k, q k * F k = ∑ b, c.weight b * F (c.index b) := by
  have mid : ψ y = gridPoint c.left + c.t/32 := c.matchMean
  have step : gridPoint c.right = gridPoint c.left + 1/32 := c.step
  have lo : 0 ≤ c.t := c.ok.1
  have hi : c.t ≤ 1 := c.ok.2
  have ne : c.left ≠ c.right := fun e ↦ by
    rw [← e] at step
    linarith only [step]
  have zero (k : Fin 65) (hk : k ∉ ({c.left,c.right} : Finset (Fin 65))) : q k = 0 := by
    by_contra nz
    have near := abs_lt.mp (h.near k nz)
    rw [mid] at near
    unfold gridPoint at near step
    have up : (k.val : ℝ) < c.left.val + 2 := by linarith only [near.2,hi]
    have down : (c.left.val : ℝ) < k.val + 1 := by linarith only [near.1,lo]
    have right : (c.right.val : ℝ) = c.left.val + 1 := by linarith only [step]
    have up' : k.val < c.left.val + 2 := by exact_mod_cast up
    have down' : c.left.val < k.val + 1 := by exact_mod_cast down
    have right' : c.right.val = c.left.val + 1 := by exact_mod_cast right
    refine hk (mem_insert.mpr ?_)
    rcases (show k.val = c.left.val ∨ k.val = c.right.val by omega) with e|e
    · exact .inl (Fin.ext e)
    · exact .inr (mem_singleton.mpr (Fin.ext e))
  have pair (G : Fin 65 → ℝ) : ∑ k, q k * G k = q c.left * G c.left + q c.right * G c.right := by
    have s := sum_subset (f := fun k ↦ q k * G k) (subset_univ ({c.left,c.right} : Finset (Fin 65)))
      fun k _ hk ↦ mul_eq_zero_of_left (zero k hk) (G k)
    exact s.symm.trans (sum_pair ne)
  have tot := pair fun _ ↦ 1
  simp only [mul_one] at tot
  rw [h.total] at tot
  have mean := pair gridPoint
  rw [h.mean,mid,step] at mean
  have right : q c.right = c.t := by linear_combination (-32)*mean + 32*gridPoint c.left*tot
  have left : q c.left = 1 - c.t := by linarith only [tot,right]
  rw [pair F,left,right,Fintype.sum_bool]
  change (1 - c.t) * F c.left + c.t * F c.right = c.t * F c.right + (1 - c.t) * F c.left
  exact add_comm _ _

/-- info: 'PaperLower.rounding_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rounding_law

/-- (47), (eq:square), with the random grid point Q(Y) of Section 4.4:
2𝔼φ(Y) ≤ 2γ'(B - h̄) - γ'²/γ ≤ γ(B - h̄)² with B = 𝔼QX and h̄ = 𝔼h(Q).

The random element (p,s) takes the value (v i, s i) with the probability `p i`, X = 𝐞·p and
Y = X - s. Given i, the score Q has the law `q i` of Q(Y i) on the grid. Of the two conditions (33)
only the second one, 𝔼sψ(Y) = 0, is needed here. -/
theorem eq_square_rounding {ι : Type} [Fintype ι] (p : ι → ℝ) (nn : ∀ i, 0 ≤ p i)
    (tot : ∑ i, p i = 1) (v : ι → ℝ × ℝ) (s Y : ι → ℝ) (hY : ∀ i, Y i = along (v i) - s i)
    (centre : ∑ i, p i * (s i * ψ (Y i)) = 0) (q : ι → Fin 65 → ℝ)
    (hq : ∀ i, IsRounding (Y i) (q i)) :
    let B := ∑ i, p i * ∑ k, q i k * (gridPoint k * along (v i))
    let h := ∑ i, p i * ∑ k, q i k * hScore (gridPoint k)
    2 * ∑ i, p i * φ (Y i) ≤ 2*γ'*(B-h) - γ'^2/γ ∧
      2*γ'*(B-h) - γ'^2/γ ≤ γ*(B-h)^2 := by
  intro B h
  have hB : B = ∑ i, p i * ∑ b, (coin (Y i)).weight b * ((coin (Y i)).U b * along (v i)) :=
    sum_congr rfl fun i _ ↦ congrArg (p i * ·)
      (rounding_law (hq i) (coin (Y i)) fun k ↦ gridPoint k * along (v i))
  have hh : h = ∑ i, p i * ∑ b, (coin (Y i)).weight b * hScore ((coin (Y i)).U b) :=
    sum_congr rfl fun i _ ↦ congrArg (p i * ·)
      (rounding_law (hq i) (coin (Y i)) fun k ↦ hScore (gridPoint k))
  rw [hB,hh]
  exact eq_square p nn tot v s Y hY centre fun i ↦ coin (Y i)

/-- info: 'PaperLower.eq_square_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_square_rounding

end PaperLower

import Tests.Paper.GridTest

/-! # A joint choice that pays

Section 4.4, Lemma 19 with the condition (33). -/

namespace PaperLower
open Domino.Transport (Coin coin)
open Finset
noncomputable section

/-! ### The random grid point Q(y) -/

/-- q is the law of Q(y). So Q(y) is a random point of the grid with the mean ψ(y), and it takes only the two grid
values next to ψ(y), or only ψ(y) itself if this is a grid value. -/
structure IsRounding (y : ℝ) (q : Fin 65 → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ q k
  total : ∑ k, q k = 1
  mean : ∑ k, q k * gridPoint k = ψ y
  near : ∀ k, q k ≠ 0 → |gridPoint k - ψ y| < 1/32

private def coinLaw {y : ℝ} (c : Coin y) (k : Fin 65) : ℝ := ∑ b, if c.index b = k then c.weight b else 0

private theorem coinLaw_sum {y : ℝ} (c : Coin y) (F : Fin 65 → ℝ) :
    ∑ k, coinLaw c k * F k = ∑ b, c.weight b * F (c.index b) := by
  simp only [coinLaw,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ by rw [sum_ite_eq,ite_eq_left (mem_univ _)]

/-- There is such a law for every y. By `rounding_sum` there is only one. -/
theorem rounding_exists (y : ℝ) : ∃ q, IsRounding y q := by
  let c := coin y
  have one := coinLaw_sum c fun _ ↦ 1
  simp only [mul_one] at one
  refine ⟨coinLaw c,fun k ↦ sum_nonneg fun b _ ↦ ?_,one.trans c.mass,(coinLaw_sum c gridPoint).trans c.mean,?_⟩
  · change 0 ≤ if c.index b = k then c.weight b else 0
    split_ifs
    · exact c.nonneg b
    · exact le_rfl
  · intro k nz
    unfold coinLaw at nz
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero nz
    have e : c.index b = k := by
      by_contra n
      exact hb (ite_eq_right n)
    rw [ite_eq_left e] at hb
    have mid : ψ y = gridPoint c.left + c.t/32 := c.matchMean
    have step : gridPoint c.right = gridPoint c.left + 1/32 := c.step
    have lo : 0 ≤ c.t := c.ok.1
    have hi : c.t ≤ 1 := c.ok.2
    rw [← e,mid,abs_lt]
    cases b with
    | false =>
      have lt : c.t < 1 := lt_of_le_of_ne hi fun h ↦ hb (show 1 - c.t = 0 from sub_eq_zero.mpr h.symm)
      change -(1/32) < gridPoint c.left - (gridPoint c.left + c.t/32) ∧
        gridPoint c.left - (gridPoint c.left + c.t/32) < 1/32
      constructor <;> linarith only [lt,lo]
    | true =>
      have pos : 0 < c.t := lt_of_le_of_ne lo fun h ↦ hb h.symm
      change -(1/32) < gridPoint c.right - (gridPoint c.left + c.t/32) ∧
        gridPoint c.right - (gridPoint c.left + c.t/32) < 1/32
      rw [step]
      constructor <;> linarith only [pos,hi]

/-- Every law of Q(y) is the one of the library. -/
private theorem rounding_sum {y : ℝ} {q : Fin 65 → ℝ} (h : IsRounding y q) (c : Coin y) (F : Fin 65 → ℝ) :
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

/-! ### The lemma -/

variable {ι : Type} [Fintype ι]

private theorem combine {A : Type} [Fintype A] (P : A → ℝ) (d g l : A → A → ℝ) :
    ∑ a, P a * ∑ a', P a' * (d a a' * g a a') - ∑ a, P a * ∑ a', P a' * (d a a' * l a a') =
      ∑ a, P a * ∑ a', P a' * (d a a' * (g a a' - l a a')) := by
  simp only [mul_sub,sum_sub_distrib]

private theorem flatten (p Y : ι → ℝ) (q : ℝ → Fin 65 → ℝ) (hq : ∀ y, IsRounding y (q y))
    (F : ι → Fin 65 → ℝ) :
    ∑ a : ι × Bool, Domino.Transport.augmented p Y a * F a.1 (Domino.Transport.classes Y a) =
      ∑ i, ∑ k, p i * q (Y i) k * F i k := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  have one : ∑ b, Domino.Transport.augmented p Y (i,b) * F i (Domino.Transport.classes Y (i,b)) =
      ∑ b, p i * ((coin (Y i)).weight b * F i ((coin (Y i)).index b)) :=
    sum_congr rfl fun b _ ↦ mul_assoc (p i) ((coin (Y i)).weight b) (F i ((coin (Y i)).index b))
  refine one.trans ?_
  rw [← mul_sum,← rounding_sum (hq (Y i)) (coin (Y i)) (F i),mul_sum]
  exact sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

private theorem in_range {u : ℝ} (h : u ∈ Set.Icc (-0.7 : ℝ) 3.25) : u ∈ Domino.Transport.scores :=
  ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩

/-- Lemma 19. The random element (p,s) takes the value (v i, s i) with the probability `p i`. Put X = 𝐞·p and Y = X - s.
Suppose that X and s lie in [-0.7, 3.25] and that (33), (eq:centre), holds: 𝔼ψ(Y) = 0 and 𝔼sψ(Y) = 0. Given (p,s), the
score Q is drawn with the law `q (Y i)` of Q(Y), which depends on Y only, and (p',Q') is an independent copy of (p,Q).
Then there is a number c with 0 ≤ c < 16/15 and 𝔼[(1+cQQ')(p·p' - log(1+cQQ'))] ≥ 2𝔼φ(Y). -/
theorem lemma19 (p : ι → ℝ) (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) (v : ι → ℝ × ℝ) (s Y : ι → ℝ)
    (hY : ∀ i, Y i = along (v i) - s i) (hX : ∀ i, along (v i) ∈ Set.Icc (-0.7 : ℝ) 3.25)
    (hs : ∀ i, s i ∈ Set.Icc (-0.7 : ℝ) 3.25) (centre : ∑ i, p i * ψ (Y i) = 0)
    (centre' : ∑ i, p i * (s i * ψ (Y i)) = 0) (q : ℝ → Fin 65 → ℝ) (hq : ∀ y, IsRounding y (q y)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 16/15 ∧ 2 * ∑ i, p i * φ (Y i) ≤
      ∑ i, ∑ k, p i * q (Y i) k * ∑ j, ∑ l, p j * q (Y j) l *
        ((1 + c * gridPoint k * gridPoint l) *
          ((v i).1 * (v j).1 + (v i).2 * (v j).2 - Real.log (1 + c * gridPoint k * gridPoint l))) := by
  have range (i : ι) : Domino.Transport.project (v i).1 (v i).2 ∈ Domino.Transport.scores := by
    rw [← along_eq (v i)]
    exact in_range (hX i)
  have shift (i : ι) : Domino.Transport.project (v i).1 (v i).2 = Y i + s i := by
    rw [← along_eq (v i),hY i,sub_add_cancel]
  obtain ⟨c,hc,small,le⟩ := Domino.Transport.rounded_payoff (x := fun i ↦ (v i).1) (y := fun i ↦ (v i).2)
    (s := s) p Y nn tot range (fun i ↦ in_range (hs i)) shift centre centre'
  refine ⟨c,hc,small,?_⟩
  have charge : ∑ i, p i * φ (Y i) = Domino.Transport.avg p fun i ↦ Domino.Transport.reward (Y i) :=
    sum_congr rfl fun i _ ↦ by rw [φ_eq]
  rw [charge]
  refine le.trans_eq ?_
  let P := Domino.Transport.augmented p Y
  let d := Domino.Transport.density (Domino.Transport.rounded Y) c
  let G := fun (i : ι) (k : Fin 65) (j : ι) (l : Fin 65) ↦ (1 + c * gridPoint k * gridPoint l) *
    ((v i).1 * (v j).1 + (v i).2 * (v j).2 - Real.log (1 + c * gridPoint k * gridPoint l))
  refine (combine P d (fun a a' ↦ (v a.1).1 * (v a'.1).1 + (v a.1).2 * (v a'.1).2)
    fun a a' ↦ Real.log (d a a')).trans ?_
  refine (flatten p Y q hq fun i k ↦ ∑ a', P a' * G i k a'.1 (Domino.Transport.classes Y a')).trans ?_
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦
    congrArg (p i * q (Y i) k * ·) (flatten p Y q hq (G i k))

/-- info: 'PaperLower.rounding_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rounding_exists
/-- info: 'PaperLower.lemma19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma19

end
end PaperLower

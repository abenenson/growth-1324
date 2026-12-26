module

public import Growth1324.Lower.Finite.Copies.Gaps.DeletionPath

/-! # Scaled copies of checked prices

Each paid code gets a copy with exactly that code. The copy takes the scores
of a source, and at most the source budget times the factor of its own path.
The pair test of two copies follows from the one original test of their two
sources, in that order. Two copies of the same source, or a copy with itself,
use the diagonal test of the source.

A copy pays a single atom. Nothing from the source's own row is added, and a
nonempty copy serves only intervals of its own length. Pair bounds using the
factor carry the hypothesis `StepGain`. The unscaled case does not need it.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump.Prices
open Finset Real Copy
open scoped Classical
noncomputable section

variable {ι τ : Type} {g : ℕ} {r : ℝ} {p q : Code}

/-- One copy for each `t`. Its code is `shape t`, and `route t` leads from the
source code to it. The budget is nonnegative and never above the real product. -/
structure Copies (r : ℝ) (b : Prices ι) (τ : Type) where
  src : τ → ι
  shape : τ → Code
  budget : τ → ℝ
  factor : τ → ℝ
  whole : ∀ t, Whole (shape t)
  nn : ∀ t, 0 ≤ budget t
  route : ∀ t, Route r (b.code (src t)) (shape t) (factor t)
  down : ∀ t, budget t ≤ factor t * b.budget (src t)

namespace Copies
variable {b : Prices ι} (K : Copies r b τ)

def prices : Prices τ where
  code := K.shape
  budget := K.budget
  score s t := b.score (K.src s) (K.src t)
  complete := K.whole
  nn := K.nn

/-- **Pair transport.** The only test used is the original one for the ordered
pair of sources. -/
theorem pair_le (hr : SmallRoot g r) (gains : StepGain g r) (s t : τ)
    (test : b.budget (K.src s) * b.budget (K.src t) * exp (b.score (K.src s) (K.src t)) ≤
      paired (rate g) (den g r) (b.code (K.src s)) (b.code (K.src t))) :
    K.budget s * K.budget t * exp (b.score (K.src s) (K.src t)) ≤
      paired (rate g) (den g r) (K.shape s) (K.shape t) := by
  have move := (K.route s).both_le hr gains (K.route t) (b.complete _) (b.complete _)
  have fs := zero_le_one.trans ((K.route s).one_le hr)
  have ft := zero_le_one.trans ((K.route t).one_le hr)
  have pay := mul_le_mul (K.down s) (K.down t) (K.nn t) (mul_nonneg fs (b.nn _))
  refine (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left test (mul_nonneg fs ft)).trans move)
  ring

/-- A copy with itself, from the diagonal test of its source. -/
theorem self_le (hr : SmallRoot g r) (gains : StepGain g r) (t : τ)
    (test : b.budget (K.src t) * b.budget (K.src t) * exp (b.score (K.src t) (K.src t)) ≤
      paired (rate g) (den g r) (b.code (K.src t)) (b.code (K.src t))) :
    K.budget t * K.budget t * exp (b.score (K.src t) (K.src t)) ≤
      paired (rate g) (den g r) (K.shape t) (K.shape t) :=
  K.pair_le hr gains t t test

/-- Two copies of one source, also from its diagonal test. -/
theorem twins_le (hr : SmallRoot g r) (gains : StepGain g r) {i : ι} {s t : τ}
    (hs : K.src s = i) (ht : K.src t = i)
    (test : b.budget i * b.budget i * exp (b.score i i) ≤
      paired (rate g) (den g r) (b.code i) (b.code i)) :
    K.budget s * K.budget t * exp (b.score i i) ≤
      paired (rate g) (den g r) (K.shape s) (K.shape t) := by
  have h := K.pair_le hr gains s t (by rw [hs,ht]; exact test)
  rwa [hs,ht] at h

/-- Two sources tested in both orders pay for their copies in both orders.
The scores need not be symmetric. -/
theorem both_orders (hr : SmallRoot g r) (gains : StepGain g r) (s t : τ)
    (one : b.budget (K.src s) * b.budget (K.src t) * exp (b.score (K.src s) (K.src t)) ≤
      paired (rate g) (den g r) (b.code (K.src s)) (b.code (K.src t)))
    (two : b.budget (K.src t) * b.budget (K.src s) * exp (b.score (K.src t) (K.src s)) ≤
      paired (rate g) (den g r) (b.code (K.src t)) (b.code (K.src s))) :
    K.budget s * K.budget t * exp (b.score (K.src s) (K.src t)) ≤
        paired (rate g) (den g r) (K.shape s) (K.shape t) ∧
      K.budget t * K.budget s * exp (b.score (K.src t) (K.src s)) ≤
        paired (rate g) (den g r) (K.shape t) (K.shape s) :=
  ⟨K.pair_le hr gains s t one,K.pair_le hr gains t s two⟩

/-- All ordered pairs of copies, from all ordered pairs of sources. -/
theorem checked (hr : SmallRoot g r) (gains : StepGain g r)
    (test : b.Checked (rate g) (den g r)) : K.prices.Checked (rate g) (den g r) :=
  fun s t ↦ K.pair_le hr gains s t (test _ _)

/-- Without scaling the gap deletion theorem suffices. No hypothesis on a step
is used here. -/
theorem unscaled_checked (hr : SmallRoot g r) (flat : ∀ t, K.budget t ≤ b.budget (K.src t))
    (test : b.Checked (rate g) (den g r)) : K.prices.Checked (rate g) (den g r) := by
  intro s t
  have pay := mul_le_mul (flat s) (flat t) (K.nn t) (b.nn _)
  exact (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans ((test _ _).trans
    ((K.route s).lift.paired_le hr (K.route t).lift (b.complete _) (K.whole s)
      (b.complete _) (K.whole t)))

/-! ### Service -/

/-- The relation `Assigned` at equal length. -/
theorem assigned (t : τ) : K.prices.Assigned (K.shape t) t :=
  .inr ⟨K.whole t,Wider.refl _⟩

/-- A copy that is not empty serves its own length only. -/
theorem length_eq {t : τ} (h : K.prices.Assigned p t) :
    K.shape t = [] ∨ (K.shape t).length = p.length :=
  h.imp id fun h ↦ h.2.len

/-- The source sits in the served interval with gap zero fixed. -/
theorem kept_zero (t : τ) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Embeds f (b.code (K.src t)) (K.shape t) := (K.route t).lift

/-- The empty copy has an empty source and no factor, so it cannot exceed it. -/
theorem seed {t : τ} (empty : K.shape t = []) :
    b.code (K.src t) = [] ∧ K.factor t = 1 ∧ K.budget t ≤ b.budget (K.src t) := by
  obtain ⟨c,f⟩ := (K.route t).nil_right empty
  refine ⟨c,f,(K.down t).trans_eq ?_⟩
  rw [f,one_mul]

/-! ### What a copy pays -/

variable [Fintype τ]

/-- The row of a copy is one atom. Its value at any site is the budget times
the weight, with no other term. -/
theorem bill (w : τ → ℝ) (t : τ) : ∑ s, K.prices.atom t s * w s = K.budget t * w t := by
  simp [atom,prices,ite_mul]

theorem charge_pair (s t : τ) :
    K.prices.charge (K.prices.atom s) (K.prices.atom t) =
      K.budget s * K.budget t * exp (b.score (K.src s) (K.src t)) :=
  charge_atom _ _ _

/-- Every certified row over the copies is paid for, paid or not. -/
theorem pays (hr : SmallRoot g r) (gains : StepGain g r) (test : b.Checked (rate g) (den g r))
    {M N : τ → ℝ} (x : K.prices.Row (rate g) (den g r) p M)
    (y : K.prices.Row (rate g) (den g r) q N) :
    K.prices.charge M N ≤ paired (rate g) (den g r) p q :=
  Prices.pays hr (K.checked hr gains test) x y

end Copies

/-! ### Copies from finite lists of deletions -/

section Lists
variable {S lo hi : ℕ} (hr : SmallRoot g r) (floor : Floors r S lo hi) (b : Prices ι)
variable (src : τ → ι) (shape : τ → Code)
variable (cuts : τ → List ℕ) (whole : ∀ t, Whole (shape t))
variable (ok : ∀ t, inner (shape t) (cuts t) = true)
variable (lift : ∀ t, Lift (b.code (src t)) (erases (shape t) (cuts t)))

/-- For each copy, the gaps to delete. The factor and the remaining code are
both read from the same list. The factor is rounded down. The budget is its
exact product with the source budget, since the site amounts are rounded on
their own and must stay below it. -/
def ofLists : Copies r b τ where
  src := src
  shape := shape
  budget t := Copy.factor S lo hi (shape t) (cuts t) * b.budget (src t)
  factor t := product r (shape t) (cuts t)
  whole := whole
  nn _ := mul_nonneg (factor_nn _ _ _ _ _) (b.nn _)
  route t := Copy.route r (cuts t) (whole t) (ok t) (lift t)
  down _ := mul_le_mul_of_nonneg_right (factor_le hr floor _ _) (b.nn _)

/-- An empty copy has nothing to delete, and keeps the source budget exactly. -/
theorem ofLists_seed {t : τ} (empty : shape t = []) :
    (ofLists hr floor b src shape cuts whole ok lift).budget t = b.budget (src t) := by
  have none : cuts t = [] := by
    have h := ok t
    rw [empty] at h
    cases e : cuts t with
    | nil => rfl
    | cons k ks => rw [e] at h; simp [inner] at h
  change Copy.factor S lo hi (shape t) (cuts t) * b.budget (src t) = _
  rw [none,factor_nil lo hi floor.scale,one_mul]

end Lists

/-! ### Site amounts

At each site the paid amounts are rounded on their own. The ratio of amount to
budget may then differ between copies of one source, so in general it cannot be read from
the source. The discount is therefore a function of the copy. -/

/-- What each copy pays at one site. `trial t` is the discount allowed there. -/
structure SitePay (B : Prices τ) (trial : τ → ℝ) where
  amount : τ → ℝ
  nn : ∀ t, 0 ≤ amount t
  le : ∀ t, amount t ≤ B.budget t * trial t

namespace SitePay
variable {B : Prices τ} {trial : τ → ℝ} (P : SitePay B trial)

/-- Paid amount over copy budget. A copy with budget zero has discount zero. -/
def discount (t : τ) : ℝ := if B.budget t = 0 then 0 else P.amount t / B.budget t

theorem amount_zero {t : τ} (zero : B.budget t = 0) : P.amount t = 0 :=
  le_antisymm ((P.le t).trans_eq (by rw [zero,zero_mul])) (P.nn t)

/-- The discount returns the paid amount exactly, also at budget zero. -/
theorem paid_eq (t : τ) : B.budget t * P.discount t = P.amount t := by
  unfold discount
  split
  · rename_i zero
    rw [mul_zero,P.amount_zero zero]
  · rename_i live
    exact mul_div_cancel₀ _ live

theorem discount_nn (t : τ) : 0 ≤ P.discount t := by
  unfold discount
  split
  · exact le_rfl
  · exact div_nonneg (P.nn t) (B.nn t)

/-- The discount is one the site allows. At budget zero this needs only that
the allowed discount is not negative. -/
theorem pay {t : τ} (site : 0 ≤ trial t) : P.discount t ≤ trial t := by
  unfold discount
  split
  · exact site
  · rename_i live
    exact (div_le_iff₀' (lt_of_le_of_ne (B.nn t) (Ne.symm live))).mpr (P.le t)

/-- The atom of a copy pays its own amount at the site, and nothing else. -/
theorem bill [Fintype τ] (t : τ) : ∑ s, B.atom t s * P.discount s = P.amount t := by
  rw [← P.paid_eq t]
  simp [atom,ite_mul]

end SitePay

/-- Source amounts `x i / S`, each multiplied by the rounded factor of the copy
and rounded down again. They never exceed what the copy budget allows. -/
def sitePay {S : ℕ} {b : Prices ι} (B : Prices τ) (lo hi : ℕ) (src : τ → ι) (shape : τ → Code)
    (cuts : τ → List ℕ)
    (budget : ∀ t, B.budget t = Copy.factor S lo hi (shape t) (cuts t) * b.budget (src t))
    (x : ι → ℕ) (trial : ι → ℝ) (fits : ∀ i, (x i : ℝ) / S ≤ b.budget i * trial i) :
    SitePay B (fun t ↦ trial (src t)) where
  amount t := scaled S lo hi (x (src t)) (shape t) (cuts t) / S
  nn _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  le t := by
    rw [budget,mul_assoc]
    exact (scaled_le _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (fits _) (factor_nn _ _ _ _ _))

end
end Domino.Checker.Direct.Cuts.Jump.Prices

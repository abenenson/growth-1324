module

public import Growth1324.Lower.Law.FirstChildren

/-! # Reconstruction of local residuals inside the retained suffix

A reconstructed bound can be stronger than the frozen bound for its
label. The earlier positions of a pass can themselves use stronger
bounds. The two inductions are on positions in the actual gap list.
-/
@[expose] public section
namespace Domino.Motif.Chain
open Predictor
noncomputable section

variable {m : Menu} {t : Frozen m} (c : Chain t) (d : Driver)
  (s : ℕ → Record) (H : ℕ → ℝ)

/-- Three allowed sources of a reconstructed lower estimate. Each
refresh may take the maximum with the independent stored guarantee. -/
inductive Estimate : ℕ → Prop
  | stored {i} (le : H i ≤ c.floor (s i)) : Estimate i
  | refresh {n} (p : d.Pass n) (cap : ℝ) (hi : d.r (n+1) ≤ cap)
      (past : ∀ i ≤ n, p.lower i ≤ H i)
      (le : H (n+1) ≤ max (c.floor (s (n+1))) (p.V (n+1)/cap-1)) : Estimate (n+1)
  | empty {n} (cap : ℝ) (hi : d.r (n+1) ≤ cap)
      (nn : 0 ≤ H n)
      (skip : ∀ k < n, d.Q k (n+1) = 0 ∧ d.bill k (n+1) = 0)
      (ha : c.a ≤ d.combined n (n+1)) (hb : c.b ≤ d.Q n (n+1))
      (le : H (n+1) ≤ max (c.floor (s (n+1))) ((c.a+c.b*H n)/cap-1)) :
      Estimate (n+1)

structure Reconstruction (n : ℕ) where
  localProof : ∀ i ≤ n, c.Estimate d s H i
  pass : d.Pass n
  earlier : ∀ i ≤ n, pass.lower i ≤ H i
  pay : (1+c.floor (s (n+1))) * d.r (n+1) ≤ pass.V (n+1)

/-- At a terminal gap either apply the next first-child payment
or replay a finite predictor from earlier gaps. -/
inductive Terminal (n : ℕ) : Prop
  | run (step : s (n+1) = (s n).advance)
      (hr : d.r (n+1) = t.actual (s n).trigger ((s n).depth+1))
      (skip : ∀ k < n, d.Q k (n+1) = 0 ∧ d.bill k (n+1) = 0)
      (ha : c.a ≤ d.combined n (n+1)) (hb : c.b ≤ d.Q n (n+1)) : Terminal n
  | replay (L : ℕ → ℝ) (proof : c.Reconstruction d s L n) : Terminal n

private theorem relax {r u Y h : ℝ} (hr : 0 < r) (hu : r ≤ u) (hh : 0 ≤ h)
    (pay : (1+(Y/r-1))*r ≤ Y → Y/r-1 ≤ h) : Y/u-1 ≤ h := by
  rcases le_total Y 0 with e|e
  · linarith only [hh,div_nonpos_of_nonpos_of_nonneg e (hr.le.trans hu)]
  refine (sub_le_sub (div_le_div_of_nonneg_left e hr hu) (le_refl (1:ℝ))).trans (pay ?_)
  rw [show 1+(Y/r-1) = Y/r by ring,div_mul_cancel₀ Y hr.ne']

/-- This inner induction never assumes that the fresh estimates are
bounded by their frozen counterparts. -/
theorem local_le {n : ℕ} (hist : ∀ i ≤ n, c.floor (s i) ≤ d.h i)
    (built : ∀ i ≤ n, c.Estimate d s H i) : ∀ i ≤ n, H i ≤ d.h i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have base := hist i hi
    have nn := (c.nn _).trans base
    cases built i hi with
    | stored le => exact le.trans base
    | @refresh k p cap up past le =>
      have e := d.predict p (fun l h ↦ (past _ h).trans (ih l (by omega) (by omega)))
      exact le.trans (max_le base (relax (d.positive _) up nn (fun g ↦ d.payment e g)))
    | @empty k cap up hn skip ha hb le =>
      refine le.trans (max_le base (relax (d.positive _) up nn ?_))
      exact d.empty_update skip ha c.nonneg hb hn (ih k (by omega) (by omega))

theorem rebuild {n : ℕ} (p : c.Reconstruction d s H n)
    (hist : ∀ i ≤ n, c.floor (s i) ≤ d.h i) :
    c.floor (s (n+1)) ≤ d.h (n+1) := by
  have g := c.local_le d s H hist p.localProof
  exact d.payment (d.predict p.pass (fun i hi ↦ (p.earlier i hi).trans (g i hi))) p.pay

/-- The outer induction recovers all the rate inequalities at this site. -/
theorem renewal (N : ℕ) (zero : (s 0).trigger = .nil)
    (check : ∀ n < N, c.Terminal d s n) :
    ∀ j ≤ N, c.floor (s j) ≤ d.h j ∧ d.Z j ≤ d.W j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have h : c.floor (s j) ≤ d.h j := by
      cases j with
      | zero => simpa [floor,zero,d.initial_h] using c.start
      | succ n =>
        have hist : ∀ i ≤ n, c.floor (s i) ≤ d.h i :=
          fun i hi ↦ (ih i (by omega) (by omega)).1
        cases check n hj with
        | run step hr skip ha hb =>
          rw [step]
          exact c.empty_payment d _ skip ha hb hr (hist n le_rfl)
        | replay L p => exact c.rebuild d s L p hist
    refine ⟨h,?_⟩
    have g := (c.nn _).trans h
    rw [Driver.h,sub_nonneg,le_div_iff₀ (d.Z_pos _),one_mul] at g
    exact g

end
end Domino.Motif.Chain

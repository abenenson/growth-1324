module

public import Growth1324.Lower.Finite.Units.UnitCredit

/-! # Removing the length and height parameters from a column test

For a positive-mean unit with the stated score, size, price and subcritical hypotheses, supply the physical reference
comparisons. The projected coordinates determine its transport and
the independent repeats provide all required finite streams.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif Motif.Column Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι κ δ : Type} [Fintype α] [Fintype ι] [Fintype κ] [Fintype δ]
variable {w : Batch α ι} {B : Prices κ} {M : Code → κ → ℝ}
variable {g a b : ℕ} {r : ℝ}

structure Comparisons (M : Code → κ → ℝ) (z d : ℝ) (w : Batch α ι)
    (pick : ι → κ) (L R : α → ℝ) (f : δ → Pair) (a b m : ℕ) where
  p : Row δ m → ℝ
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  left : (Fin m → α) → Row δ m
  right : (Fin m → α) → Row δ m
  same : ∀ G : Row δ m → ℝ,
    (∑ v, w.law v * G (left v)) = ∑ v, w.law v * G (right v)
  lhs : Reference M z d w left pick L p (bottom f)
  rhs : Reference M z d w right pick R (columnMass f z a b) (top f)
/-- Under the stated hypotheses, comparisons for every repetition count make the mean credits plus twice the mean expense nonpositive. -/
theorem unit_limit (hm : 0 < w.mean) (pick : ι → κ) (x y : ι → ℝ)
    (hx : ∀ i, project (x i) (y i) ∈ scores)
    (shift : ∀ i, project (x i) (y i) = w.z i + w.s i)
    (score : ∀ i j, B.score (pick i) (pick j) = x i*x j + y i*y j)
    (f : δ → Pair) (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : κ} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e)
    (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (L R : α → ℝ) (cmp : ∀ m, Comparisons M (Cuts.rate g) (den g r) w pick L R f a b m) :
    avg w.p L + avg w.p R + 2 * avg w.p w.expense ≤ 0 := by
  obtain ⟨s,hs,price⟩ := one_edge f h hf hr hl test empty pos
  obtain ⟨c,A,hc,hu,hA,gain⟩ := window_gain hm x y hx shift
  by_contra! bad
  let N := ((a+b:ℕ):ℝ)
  obtain ⟨t,ht,ht',small⟩ := small_fee (inv_pos.mpr hs) bad (show 0 ≤ 2*N by
    unfold N; positivity)
  have lt : t*s ≤ 1 := (le_div_iff₀ hs).mp (by rw [one_div]; exact ht'.le)
  have hs' := mul_pos ht hs
  refine small.not_ge ?_
  refine window_limit (C := (w.source hm).cap) (D := border (Cuts.rate g)) hm
    (w.source hm).variance_nonneg hA (log_nonpos hs'.le lt) ?_
  intro m k ε live ep gap
  have hk : (k:ℝ) ≤ m*w.mean := by
    push_cast at gap
    linarith only [gap,Nat.cast_nonneg (α := ℝ) (w.source hm).cap,
      mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) m)]
  have g₁ := gain m k (ε*m) (by positivity) gap
  let P := cmp m
  have same (G : Row δ m → ℝ) :
      (∑ i, (stream hm m k).mass i * G ((readView hm P.left pick L).key i)) =
      ∑ i, (stream hm m k).mass i * G ((readView hm P.right pick R).key i) := by
    exact (delayed_avg hm (fun v ↦ G (P.left v))).trans
      ((P.same G).trans (delayed_avg hm (fun v ↦ G (P.right v))).symm)
  have le := price M rows t ht lt m k _ _ (stream hm m k) (stream hm m k)
    (readView hm P.left pick L) (readView hm P.right pick R) P.p P.nn P.norm
    (ref_view hm P.lhs k) (ref_view hm P.rhs k)
    (visible hm _ _ _) (visible hm _ _ _) same c hc hu
  unfold readView at le
  rw [revenue_eq hm B pick x y score] at le
  have cost := (add_le_add (add_le_add
    (net_ge hm P.left pick L hs' lt ep live hk)
    (net_ge hm P.right pick R hs' lt ep live hk)) g₁).trans le
  unfold allowance spread at cost
  unfold N
  linarith only [cost]

end
end Domino.Transport.Batch

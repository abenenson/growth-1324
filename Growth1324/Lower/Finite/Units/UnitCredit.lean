module

public import Growth1324.Lower.Finite.Units.WindowLimit

/-! # Per-unit credits for a delayed sample

The potential argument uses a sum of log credits on the units. The
independent delay changes only the deletion charge. Its probability
therefore disappears exactly from the reference comparisons.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif.Column Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι κ δ : Type} [Fintype α] [Fintype ι] {w : Batch α ι} (hm : 0 < w.mean)
variable {m : ℕ}

def credits (F : α → ℝ) (v : Fin m → α) := ∑ i, F (v i)

def readView (key : (Fin m → α) → δ) (pick : ι → κ) (F : α → ℝ) :=
  view hm key pick (credits F)

omit [Fintype α] in
theorem credits_cons (F : α → ℝ) (a : α) (v : Fin m → α) :
    credits F (Fin.cons a v : Fin (m+1) → α) = F a + credits F v := by
  simp only [credits,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem credits_mean (w : Batch α ι) (F : α → ℝ) (m : ℕ) :
    (∑ v : Fin m → α, w.law v * credits F v) = m*avg w.p F := by
  induction m with
  | zero => simp [credits]
  | succ m ih =>
    rw [cons_sum]
    have e := join_avg w.p (w.law (m := m)) w.norm (w.law_norm m) F (credits F)
    simp only [avg,Fintype.sum_prod_type,ih] at e
    simp only [law_cons,credits_cons,e,Nat.cast_succ,add_mul,one_mul,avg]
    exact add_comm _ _

theorem net_ge (key : (Fin m → α) → δ) (pick : ι → κ) (F : α → ℝ)
    {σ ε : ℝ} (hs : 0 < σ) (hσ : σ ≤ 1) (he : 0 < ε)
    (h : 0 < m) {k : ℕ} (hk : (k:ℝ) ≤ m*w.mean) :
    m*avg w.p F + allowance hm m k ε * log σ ≤
    ∑ i, (stream hm m k).mass i * (readView hm key pick F).net σ k i := by
  have h' := mul_le_mul_of_nonpos_right (loss_mean hm m k h he hk) (log_nonpos hs.le hσ)
  simp only [stream,readView,view,View.net,mul_add,sum_add_distrib]
  rw [delayed_avg hm (credits F),credits_mean]
  refine add_le_add le_rfl ?_
  simp only [Checker.Direct.Cuts.Jump.loss,missed,List.length_map,← mul_assoc,← sum_mul] at h' ⊢
  exact h'

variable [Fintype κ] [Fintype δ]

def Reference (M : Code → κ → ℝ) (z d : ℝ) (w : Batch α ι)
    (key : (Fin m → α) → δ) (pick : ι → κ) (F : α → ℝ)
    (p : δ → ℝ) (side : δ → List Forest) :=
  ∀ G : δ → List κ → ℝ, (∀ t u, 0 ≤ G t u) →
    (∑ v, w.law v * exp (credits F v) *
      G (key v) ((w.tape v).map fun i ↦ pick i.1)) ≤ ∑ a, p a * tally M z d (side a) (G a)

theorem ref_view {M : Code → κ → ℝ} {z d : ℝ}
    {key : (Fin m → α) → δ} {pick : ι → κ} {F : α → ℝ} {p : δ → ℝ}
    {side : δ → List Forest} (h : Reference M z d w key pick F p side) (k : ℕ) :
    (readView hm key pick F).Dom (stream hm m k) z d M p side := by
  intro G hg
  simp only [readView,view,stream,mul_assoc]
  rw [delayed_avg hm (fun v ↦ exp (credits F v) *
    G (key v) ((w.tape v).map fun i ↦ pick i.1))]
  simpa only [mul_assoc] using h G hg

end
end Domino.Transport.Batch

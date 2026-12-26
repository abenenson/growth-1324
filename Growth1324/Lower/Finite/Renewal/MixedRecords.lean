module

public import Growth1324.Lower.Finite.Renewal.WordPopulations
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Mixing records with different alphabets

Tags retain the chosen component and its pre-draw pivot. They are
available before the coin is sampled. The flux scales by the original
mixture probabilities, with no normalization by component length.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset
noncomputable section

variable {α β ι κ : Type}

def tag (f : ι → κ) (a : ι × Bool) := (f a.1,a.2)

theorem trace_map (f : ι → κ) (F : κ → ℝ) (u : List ι) :
    traceSum F (u.map f) = traceSum (fun a ↦ F (f a)) u := by
  simp only [traceSum,List.map_map,Function.comp_def]

theorem read_map (f : ι → κ) (F : κ → ℝ) (u : List ι) (i : ℕ) :
    onMark F (u.map f) i = onMark (fun a ↦ F (f a)) u i := by
  rw [onMark,onMark,List.getElem?_map]
  cases u[i]? <;> rfl

theorem tag_past [Fintype α] [Fintype ι] (w : Batch α ι) (f : ι → κ)
    (z : κ → ℝ) (hz : ∀ i, z (f i) = w.z i)
    (i : ℕ) (G : List (κ × Bool) → ℝ) :
    ∑ a, w.p a * (onMark (rounded z) ((w.word a).map (tag f)) i *
      G (((w.word a).map (tag f)).take i)) = 0 := by
  have e : (fun a ↦ rounded z (tag f a)) = rounded w.z := by
    funext a
    exact congrArg (fun t ↦ Grid.value ((coin t).index a.2)) (hz a.1)
  simp only [read_map,e,← List.map_take]
  exact w.past i (fun u ↦ G (u.map (tag f)))

variable {J : Type} [Fintype J] {A I : J → Type}
variable [∀ j, Fintype (A j)] [∀ j, Fintype (I j)]

def mix (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1)
    (w : ∀ j, Batch (A j) (I j)) : Batch (Σ j, A j) (Σ j, I j) where
  p a := p a.1 * (w a.1).p a.2
  nonneg a := mul_nonneg (hp _) ((w a.1).nonneg _)
  norm := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) hn
    change (∑ a, p j * (w j).p a) = p j
    rw [← mul_sum,(w j).norm,mul_one]
  word a := ((w a.1).word a.2).map (tag (Sigma.mk a.1))
  z i := (w i.1).z i.2
  s i := (w i.1).s i.2
  site i := (w i.1).site _
  flux i := p i.1 * (w i.1).flux i.2
  nn i := mul_nonneg (hp _) ((w i.1).nn _)
  centered := by
    rw [avg,Fintype.sum_sigma]
    refine sum_eq_zero fun j _ ↦ ?_
    simp only [mul_assoc,← mul_sum]
    exact mul_eq_zero_of_right _ (w j).centered
  orth := by
    rw [avg,Fintype.sum_sigma]
    refine sum_eq_zero fun j _ ↦ ?_
    simp only [mul_assoc,← mul_sum]
    exact mul_eq_zero_of_right _ (w j).orth
  visit := by
    intro F
    rw [avg,Fintype.sum_sigma,split_draw,avg,Fintype.sum_sigma]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [trace_map,mul_assoc,← mul_sum]
    have h := (w j).visit (fun a ↦ F (tag (Sigma.mk j) a))
    rw [split_draw] at h
    exact congrArg (p j * ·) h
  past := by
    intro i G
    rw [avg,Fintype.sum_sigma]
    refine sum_eq_zero fun j _ ↦ ?_
    simp only [mul_assoc,← mul_sum]
    exact mul_eq_zero_of_right _ (tag_past (w j) (Sigma.mk j)
      (fun a ↦ (w a.1).z a.2) (fun _ ↦ rfl) i G)

end
end Domino.Transport.Batch

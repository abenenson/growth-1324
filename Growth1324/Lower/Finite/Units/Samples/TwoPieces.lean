module

public import Growth1324.Lower.Finite.Units.Samples.OnePiece

/-! # Two independent piece samples in one unit -/
@[expose] public section
namespace Domino.Transport.Sample
open Finset Real Gibbs Gibbs.Network Motif Motif.Column Checker Checker.Direct
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {κ : Type} (s t : Sample κ)

def pair : Sample κ where
  Paths := s.Paths × t.Paths
  Labels := s.Labels ⊕ t.Labels
  w := s.w.pair t.w
  pick := Sum.elim s.pick t.pick

theorem pair_mean : (s.pair t).w.mean = s.w.mean + t.w.mean := by
  have h := Batch.join_avg s.w.p t.w.p s.w.norm t.w.norm
    (fun a ↦ ((s.w.word a).length:ℝ)) (fun b ↦ ((t.w.word b).length:ℝ))
  simp only [pair,Batch.pair,Batch.mean,List.length_append,List.length_map,Nat.cast_add]
  exact h

theorem mean_nn : 0 ≤ s.w.mean :=
  sum_nonneg fun _ _ ↦ mul_nonneg (s.w.nonneg _) (Nat.cast_nonneg _)

theorem pair_expense (a : s.Paths) (b : t.Paths) :
    (s.pair t).w.expense (a,b) = s.w.expense a + t.w.expense b := by
  simp only [pair,Batch.pair,Batch.expense,traceSum,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,Batch.tag,Sum.elim_inl,Sum.elim_inr]

theorem pair_labels (a : s.Paths) (b : t.Paths) :
    (s.pair t).w.labels (s.pair t).pick (a,b) =
      s.w.labels s.pick a ++ t.w.labels t.pick b := by
  simp only [pair,Batch.pair,Batch.labels,List.map_append,List.map_map,Function.comp_def,
    Batch.tag,Sum.elim_inl,Sum.elim_inr]

variable {s t} {X : κ → ℝ}
/-- Pairing samples preserves agreement with the same projected values. -/
theorem Correct.pair (h : s.Correct X) (k : t.Correct X) : (s.pair t).Correct X := by
  rintro (i|j)
  · exact h i
  · exact k j

variable [Fintype κ] {g N : ℕ} {r : ℝ} {B : Prices κ} {M : Code → κ → ℝ}
/-- With a small root and valid rows, independent paying samples pay for the concatenation at the sum of their credits. -/
theorem Pays.pair {l k : List Forest} {A C : ℝ}
    (hr : SmallRoot g r) (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (h : s.Pays (Cuts.rate g) (den g r) M l A)
    (u : t.Pays (Cuts.rate g) (den g r) M k C) :
    (s.pair t).Pays (Cuts.rate g) (den g r) M (l ++ k) (A+C) := by
  intro G hg
  rw [Batch.tally_append]
  refine le_trans ?_ (h _ (fun _ ↦ tally_nn M hr rows k (fun _ ↦ hg _)))
  change (∑ x : s.Paths × t.Paths, s.w.p x.1 * t.w.p x.2 * exp
    (A+C-(s.pair t).w.expense x) * G ((s.pair t).w.labels (s.pair t).pick x)) ≤ _
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun a _ ↦ le_trans ?_ (mul_le_mul_of_nonneg_left
    (u (fun v ↦ G (s.w.labels s.pick a ++ v)) (fun _ ↦ hg _))
    (mul_nonneg (s.w.nonneg _) (exp_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ le_of_eq ?_
  simp only [pair_expense,pair_labels,exp_sub,exp_add]
  ring
/-- A draw of positive probability at the chosen gap gives the sampled word positive mean length. -/
theorem read_active {d : Network N κ} (h : d.Tests) (j : Gap N)
    (hm : ∃ a, 0 < d.prob j a) : 0 < (read h j).w.mean := by
  have len (v : List (Draw N κ)) (k : Gap N) : (emit k v).length = v.length := by
    induction v generalizing k with
    | nil => rfl
    | cons a v ih => simp [emit,ih]
  simp only [read,Tests.batch,Batch.mean,len]
  exact h.mean_pos j hm

end
end Domino.Transport.Sample

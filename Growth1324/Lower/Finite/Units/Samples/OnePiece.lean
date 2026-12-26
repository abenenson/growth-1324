module

public import Growth1324.Lower.Finite.Units.Samples.ReflectedColumn

/-! # The actual one-piece credit comparison

All gap choices and coin outcomes remain in the sample. A projected
label records its color. The credit is the log normalizer less log two
and the realized sum of mark expenses.
-/
@[expose] public section
namespace Domino.Transport
open Finset Real Gibbs Gibbs.Network Motif Motif.Column Checker Checker.Direct
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

structure Sample (κ : Type) where
  Paths : Type
  Labels : Type
  [fa : Fintype Paths]
  [fi : Fintype Labels]
  w : Batch Paths Labels
  pick : Labels → κ

attribute [instance] Sample.fa Sample.fi

namespace Sample
variable {κ : Type} [Fintype κ] (s : Sample κ)

def Pays (z d : ℝ) (M : Code → κ → ℝ) (l : List Forest) (L : ℝ) :=
  ∀ G : List κ → ℝ, (∀ v, 0 ≤ G v) →
    (∑ a, s.w.p a * exp (L-s.w.expense a) * G (s.w.labels s.pick a)) ≤
      tally M z d l G

def Correct (X : κ → ℝ) := ∀ i, X (s.pick i) = s.w.z i + s.w.s i

variable {N g : ℕ} {r : ℝ} {B : Prices κ} {M : Code → κ → ℝ}

def read {d : Network N κ} (h : d.Tests) (j : Gap N) : Sample κ where
  Paths := Path N κ
  Labels := Label N κ
  w := h.batch j
  pick a := a.2.2

omit [Fintype κ] in
theorem colors (j : Gap N) (v : List (Draw N κ)) :
    (emit j v).map (fun a ↦ a.1.2.2) = v.map (fun a ↦ a.1.2) := by
  induction v generalizing j with
  | nil => rfl
  | cons _ _ ih => simp only [emit,List.map_cons,ih]

theorem spent (d : Network N κ) (j : Gap N) (v : List (Draw N κ)) :
    traceSum (fun i ↦ reward (d.offset i.1)) (emit j v) = d.expense j v := by
  induction v generalizing j with
  | nil => simp [traceSum,emit,Network.expense]
  | cons a v ih =>
    rw [emit,Network.expense,← ih]
    simp only [traceSum,List.map_cons,List.sum_cons]
    rfl

theorem credit {d : Network N κ} (h : d.Tests) (j : Gap N) (v : List (Draw N κ)) :
    d.law j v * exp (log (d.Z j) - log 2 - d.expense j v) ≤ d.reference j v := by
  rw [exp_sub,exp_sub,exp_log (d.positive _),exp_log (by norm_num : (0:ℝ)<2),
    ← mul_div_assoc,div_le_iff₀ (exp_pos _),← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  linarith only [h.telescope j v]

variable (hr : SmallRoot g r) (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
  (a : Forest) (Z : ℕ → ℝ) (hz : ∀ n, 0 < Z n) (X : κ → ℝ) (hx : ∀ i, X i ∈ scores)

local notation "D" => sampler hr rows (Motif.Context.code a) Z hz X hx
/-- At the final gap of a tested sampler, the offset and pivot sum to the projected color value. -/
theorem read_correct (h : (D).Tests) : (read h (Fin.last _)).Correct X := by
  intro i
  change X i.2.2 = (D).diff i.1 i.2 + (D).pivot i.1
  rw [Network.diff,sub_add_cancel]
  rfl
/-- A tested sampler at the final gap satisfies the one-piece payment bound with credit `log (Z (nodes a)) - log 2`. -/
theorem read_pays (h : (D).Tests) :
    (read h (Fin.last _)).Pays (Cuts.rate g) (den g r) M [a] (log (Z (nodes a)) - log 2) := by
  intro G hg
  have e : tally M (Cuts.rate g) (den g r) [a] G =
      samplePiece hr rows (fun _ ↦ Z) (fun _ ↦ hz) X hx a G := by
    rw [← ribbon_eq hr rows (fun _ ↦ Z) (fun _ ↦ hz) X hx]
    simp only [ribbon,List.append_nil]
  rw [e,← Motif.Context.code_length a]
  unfold samplePiece
  refine sum_le_sum fun v _ ↦ ?_
  simp only [read,Batch.expense,Batch.labels,Tests.batch,spent,colors]
  exact mul_le_mul_of_nonneg_right (credit h _ _) (hg _)

end Sample
end
end Domino.Transport

module

public import Growth1324.Lower.Finite.Units.Samples.TwoPieces

/-! # Changing the weight of reflected samples

The mixture keeps the two piece labels. On the outgoing side use
their original law. On the incoming side multiply by the ratio of
the physical weight to that law. The sample conditionally on the
labels is unchanged.
-/
@[expose] public section
namespace Domino.Transport.Sample
open Finset Real Motif Motif.Column Checker Checker.Direct Checker.Direct.Cuts
open Checker.Direct.Cuts.Jump Batch
noncomputable section

variable {κ δ : Type} [Fintype δ]
variable (S : δ × δ → Sample κ) (p : δ × δ → ℝ) (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)

abbrev Atom := Σ i, (S i).Paths
abbrev Marked := Σ i, (S i).Labels

def blend : Batch (Atom S) (Marked S) :=
  mix p (fun i ↦ (hp i).le) ht (fun i ↦ (S i).w)

def select (i : Marked S) := (S i.1).pick i.2

def gross (L : δ × δ → ℝ) (a : Atom S) := L a.1 - (S a.1).w.expense a.2

local notation "W" => blend S p hp ht

theorem projection : Projects W Sigma.fst p := by
  intro F
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  change (∑ a, p i * (S i).w.p a * F i) = _
  rw [← sum_mul,← mul_sum,(S i).w.norm,mul_one]

theorem positive (active : ∃ i, 0 < (S i).w.mean) : 0 < (W).mean := by
  have e : (W).mean = ∑ i, p i * (S i).w.mean := by
    rw [mean,Fintype.sum_sigma]
    simp only [blend,mix,List.length_map,mean,mul_sum,mul_assoc]
  rw [e]
  obtain ⟨i,hi⟩ := active
  exact sum_pos' (fun j _ ↦ mul_nonneg (hp j).le (S j).mean_nn)
    ⟨i,mem_univ _,mul_pos (hp i) hi⟩

theorem gross_avg (L : δ × δ → ℝ) :
    avg (W).p (gross S L) = avg p L - avg (W).p (W).expense := by
  have e (a : Atom S) : gross S L a = L a.1 - (W).expense a := by
    simp only [gross,blend,mix,expense,traceSum,List.map_map,Function.comp_def,tag]
  simp only [avg,e,mul_sub,sum_sub_distrib]
  rw [projection S p hp ht L]

variable [Fintype κ] {M : Code → κ → ℝ} {z d : ℝ} {L Q : δ × δ → ℝ} {f : δ → Pair}

theorem local_of_pay (paid : ∀ i, (S i).Pays z d M (side f [i]) (L i))
    (T : δ × δ → ℝ) (change : ∀ i, p i * exp (T i-L i) = Q i) :
    Local M z d W Sigma.fst (select S) (gross S T) Q f := by
  intro G hg
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← change]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paid i (G i) (hg i))
    (mul_nonneg (hp i).le (exp_pos _).le))
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [blend,mix,labels,select,tag,List.map_map,Function.comp_def,gross,exp_sub]
  field_simp

end
end Domino.Transport.Sample

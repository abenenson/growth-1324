module

public import Growth1324.Lower.Finite.Units.Samples.ReweightedUnits

/-! # The symmetric reflected mass is at most one

Normalize the physical weights after multiplying by the exponential of the sum of the two
credits. The incoming credit is the log normalizer less the outgoing
credit on the exchanged pair. Symmetry cancels the latter in the
expectation.
-/
@[expose] public section
namespace Domino.Transport.Sample
open Finset Real Motif Motif.Column Checker Checker.Direct Checker.Direct.Cuts
open Checker.Direct.Cuts.Jump Batch
noncomputable section

variable {κ δ : Type} [Fintype δ] [Fintype κ]
variable {g a b : ℕ} {r : ℝ} {B : Prices κ} {M : Code → κ → ℝ}

def duplex (f : δ → Pair) (z : ℝ) (a b : ℕ) (L : δ × δ → ℝ) :=
  ∑ i, perUnit f z a b i * exp (L i + L i.swap)

theorem normalized (q : δ × δ → ℝ) (hq : ∀ i, 0 < q i)
    (sym : ∀ i, q i.swap = q i) (L : δ × δ → ℝ)
    (high : 1 < ∑ i, q i * exp (L i + L i.swap)) :
    ∃ p T : δ × δ → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, p i.swap = p i) ∧
      (∀ i, p i * exp (T i-L i) = q i) ∧ 0 < avg p L + avg p T := by
  let Z := ∑ i, q i * exp (L i + L i.swap)
  let p (i : δ × δ) := q i * exp (L i + L i.swap) / Z
  have hz : 0 < Z := one_pos.trans high
  have hn : (∑ i, p i) = 1 := by
    unfold p
    rw [← sum_div]
    exact div_self hz.ne'
  have hp (i : δ × δ) : p i.swap = p i := by
    simp only [p,sym,Prod.swap_swap,add_comm (L i.swap)]
  refine ⟨p,fun i ↦ log Z - L i.swap,fun i ↦ div_pos (mul_pos (hq i) (exp_pos _)) hz,
    hn,hp,?_,?_⟩
  · intro i
    unfold p
    rw [exp_add,exp_sub,exp_sub,exp_log hz]
    field_simp
  · have e : (∑ i, p i * L i.swap) = ∑ i, p i * L i := by
      simpa only [Equiv.prodComm_apply,hp] using
        (Equiv.prodComm δ δ).sum_comp (fun i ↦ p i * L i)
    simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,e]
    linarith only [log_pos (show 1 < Z from high)]
/-- For injective fixed-size pairs under the stated price and subcritical hypotheses, correct paying samples with some positive mean give `duplex ≤ 1`. -/
theorem duplex_le (f : δ → Pair) (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : κ} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e)
    (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (x y : κ → ℝ) (hx : ∀ i, project (x i) (y i) ∈ scores)
    (score : ∀ i j, B.score i j = x i*x j + y i*y j)
    (S : δ × δ → Sample κ) (L : δ × δ → ℝ)
    (active : ∃ i, 0 < (S i).w.mean)
    (ok : ∀ i, (S i).Correct (fun u ↦ project (x u) (y u)))
    (paid : ∀ i, (S i).Pays (Cuts.rate g) (den g r) M (side f [i]) (L i)) :
    duplex f (Cuts.rate g) a b L ≤ 1 := by
  by_contra! high
  have hz := (Jump.positive hr).1
  have nn (i : δ × δ) : 0 < perUnit f (Cuts.rate g) a b i :=
    mul_pos (mul_pos (pow_pos hz _) (shuffles_pos _)) (mul_pos (pow_pos hz _) (shuffles_pos _))
  have flip (i : δ × δ) : perUnit f (Cuts.rate g) a b i.swap =
      perUnit f (Cuts.rate g) a b i := mul_comm _ _
  obtain ⟨p,T,hp,ht,sym,change,profit⟩ := normalized _ nn flip L high
  have first := local_of_pay S p hp ht (Q := p) paid L (fun i ↦ by simp)
  have last := local_of_pay S p hp ht paid T change
  have cmp := comparison hr rows (fun i ↦ (hp i).le) sym (projection S p hp ht) first last
  have mean := positive S p hp ht active
  have cost := unit_limit mean (select S) (x ∘ select S) (y ∘ select S)
    (fun i ↦ hx _) (fun i ↦ ok i.1 i.2) (fun i j ↦ score _ _) f h hf hr hl test empty pos
    rows (gross S L) (gross S T) cmp
  rw [gross_avg,gross_avg] at cost
  linarith only [profit,cost]

end
end Domino.Transport.Sample

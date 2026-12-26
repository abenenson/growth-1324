module

public import Growth1324.Lower.Finite.Units.Samples.ReflectedMass
public import Growth1324.Lower.Law.PairMass

/-! # Recovering the factor four at fixed sizes

The symmetric mass is the square of the single-piece mass divided
by sixteen. In each orientation the first sample contributes the
mirrored first forest and the second the mirrored second forest.
-/
@[expose] public section
namespace Domino.Motif.Frozen
open Finset Real Forest Column Transport Transport.Batch Transport.Sample
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {κ δ : Type} [Fintype δ] [Fintype κ]
variable {g a b : ℕ} {r z d : ℝ} {B : Prices κ} {M : Code → κ → ℝ}
variable {m : Menu} (t : Frozen m)

def credit (u : Forest) := t.finalLog u - log 2

def double (f : δ → Pair) (i : δ × δ) :=
  t.credit (f i.1).1.mirror + t.credit (f i.2).2.mirror

theorem twice_eq (f : δ → Pair) (h : Sized f a b) (z : ℝ) :
    16 * duplex f z a b (t.double f) = (∑ i, t.finalMass z (f i))^2 := by
  rw [duplex,Fintype.sum_prod_type,sq,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [perUnit,double,credit,finalMass,size,(h i).1,(h i).2,(h j).1,(h j).2,
    Prod.fst_swap,Prod.snd_swap,exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem fixed_mass (f : δ → Pair) (h : Sized f a b) (hf : Function.Injective f) (ab : 0 < a+b)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : κ} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e)
    (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (x y : κ → ℝ) (hx : ∀ i, project (x i) (y i) ∈ scores)
    (score : ∀ i j, B.score i j = x i*x j + y i*y j)
    (S : Forest → Sample κ) (active : ∀ u, 0 < nodes u → 0 < (S u).w.mean)
    (ok : ∀ u, (S u).Correct (fun i ↦ project (x i) (y i)))
    (paid : ∀ u, (S u).Pays (Cuts.rate g) (den g r) M [u] (t.credit u)) :
    ∑ i, t.finalMass (Cuts.rate g) (f i) ≤ 4 := by
  by_cases ne : Nonempty δ
  · let U (i : δ × δ) := (S (f i.1).1.mirror).pair (S (f i.2).2.mirror)
    have live : ∃ i, 0 < (U i).w.mean := by
      obtain ⟨i⟩ := ne
      refine ⟨(i,i),?_⟩
      simp only [U,Sample.pair_mean]
      by_cases ha : 0 < a
      · exact add_pos_of_pos_of_nonneg (active _ (by rw [nodes_mirror,(h i).1]; exact ha))
          (mean_nn _)
      exact add_pos_of_nonneg_of_pos (mean_nn _)
        (active _ (by rw [nodes_mirror,(h i).2]; omega))
    have le := duplex_le f h hf hr hl test empty pos rows x y hx score U (t.double f) live
      (fun i ↦ (ok _).pair (ok _))
      (fun i ↦ Pays.pair hr rows (paid (f i.1).1.mirror) (paid (f i.2).2.mirror))
    have e := t.twice_eq f h (Cuts.rate g)
    nlinarith only [le,e]
  · have : IsEmpty δ := not_nonempty_iff.mp ne
    simp

end
end Domino.Motif.Frozen

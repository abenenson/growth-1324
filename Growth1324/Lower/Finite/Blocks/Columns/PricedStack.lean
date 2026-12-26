module

public import Growth1324.Lower.Finite.Blocks.EmptyRepresentative
public import Growth1324.Lower.Finite.Blocks.Columns.StaircaseEmbedding

/-! # The stack estimate with priced marks

Each interface sums all choices of deleted blocks on both sides. The
empty-axis discount is independent of the column length and height.
Only the two lists touching an interface pay its deletion surcharge.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Context Forest Finset
noncomputable section

variable {α ι : Type} [Fintype ι] {a b m n g : ℕ} {r t δ : ℝ}

def priced (B : Prices ι) (M : Code → ι → ℝ) (z d σ : ℝ) : Interface :=
  fun l k ↦ thin z d (fun p ↦ σ * Prices.mass M p) l (fun xs ↦
    thin z d (fun q ↦ σ * Prices.mass M q) k
      (zipped (fun a c ↦ B.charge (M a) (M c)) 1 xs))

variable {B : Prices ι} {M : Code → ι → ℝ}
variable (f : α → Pair)

theorem priced_nn (hr : SmallRoot g r) (hm : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (ht : 0 ≤ t) (l k : List Forest) : 0 ≤ priced B M (Cuts.rate g) (den g r) t l k := by
  have nz (p : Code) : 0 ≤ t * Prices.mass M p :=
    mul_nonneg ht (sum_nonneg fun i _ ↦ (hm p).nn hr i)
  have hn (a c : Code) : 0 ≤ B.charge (M a) (M c) :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg ((hm a).nn hr i) ((hm c).nn hr j)) (Real.exp_pos _).le
  exact parts_nn hr l fun u ↦ erase_pos nz u fun xs ↦ parts_nn hr k fun v ↦
    erase_pos nz v fun ys ↦ along_nn hn zero_le_one xs.reverse ys

theorem weight_le (h : Sized f a b) (hr : SmallRoot g r)
    (K : Interface) (hn : ∀ l k, 0 ≤ K l k)
    (pay : ∀ l k, K l k ≤ (1+t)^(nodes (combine l)+nodes (combine k)) *
      physicalK (Cuts.rate g) l k) (v : Fin (n+1) → Row α m) :
    weightAt f (Cuts.rate g) a b K v ≤
      ((1+t)^(m*(a+b)+m*(a+b)))^n *
        weightAt f (Cuts.rate g) a b (physicalK (Cuts.rate g)) v := by
  have hz := (positive hr).1.le
  have e := prod_le_prod₀ (s := univ) (f := fun i : Fin n ↦
    K (bottom f (v i.castSucc)) (top f (v i.succ)))
    (g := fun i ↦ (1+t)^(m*(a+b)+m*(a+b)) *
      physicalK (Cuts.rate g) (bottom f (v i.castSucc)) (top f (v i.succ)))
    (fun _ _ ↦ hn _ _) (fun i _ ↦ by
      simpa only [(dimensions f h _).1,(dimensions f h _).2] using
        pay (bottom f (v i.castSucc)) (top f (v i.succ)))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at e
  rw [weightAt,weightAt,mul_left_comm (_^n)]
  exact mul_le_mul_of_nonneg_left e
    (prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by unfold shuffles; positivity)

theorem priced_le [Fintype α] (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : ι} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Code → ι → ℝ, (∀ p, B.Row (Cuts.rate g) (den g r) p (M p)) →
      ∀ t : ℝ, 0 ≤ t → ∀ m n : ℕ,
      ∑ v : Fin (n+1) → Row α m,
        weightAt f (Cuts.rate g) a b (priced B M (Cuts.rate g) (den g r) (t*δ)) v ≤
        ((1+t)^(m*(a+b)+m*(a+b)))^n *
          ((1-stanleyWilf1324*Cuts.rate g)⁻¹)^(3*n+2) := by
  obtain ⟨δ,hd,pay⟩ := both_paid hr test empty pos
  refine ⟨δ,hd,?_⟩
  intro M hm t ht m n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_le f h hf hr hl m n) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun v _ ↦ weight_le f h hr _ (priced_nn hr hm (mul_nonneg ht hd.le))
    (pay M M hm hm t ht) v

end
end Domino.Motif.Column

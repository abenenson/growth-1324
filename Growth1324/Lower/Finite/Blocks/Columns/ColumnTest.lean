module

public import Growth1324.Lower.Finite.Blocks.Columns.StackPotential

/-! # A positive test for the physical column labels

The side length is m times the total size of a single piece. The
bound has a constant term independent of m and a tunable linear term.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Context Forest Finset Real
noncomputable section

variable {α ι : Type} [Fintype ι] {a b m g : ℕ} {r t : ℝ} (f : α → Pair)

def cost (z t : ℝ) (m n : ℕ) :=
  2 * ((1+t)^(m*n+m*n) * ((1-stanleyWilf1324*z)⁻¹)^3)

def border (z : ℝ) := log 2 + 3 * log ((1-stanleyWilf1324*z)⁻¹)

theorem shuffles_pos (p : Pair) : 0 < shuffles p := by
  rw [Context.ways,Nat.cast_pos]
  have h : Nonempty (Layout p.1 p.2.mirror) :=
    ⟨⟨⟨fun _ ↦ 0,monotone_const⟩,fun _ _ _ _ ↦ Profile.bounded _ 0⟩⟩
  exact Nat.card_pos

theorem column_pos {z : ℝ} (hz : 0 < z) (a b : ℕ) (w : Row α m) :
    0 < columnMass f z a b w :=
  prod_pos fun _ _ ↦ mul_pos (mul_pos (pow_pos hz _) (shuffles_pos _))
    (mul_pos (pow_pos hz _) (shuffles_pos _))

theorem price_growth {z : ℝ} (hl : stanleyWilf1324*z < 1) (ht : 0 ≤ t) (m n : ℕ) :
    0 < cost z t m n ∧ log (cost z t m n) ≤ border z + 2*m*n*t := by
  have hv : 0 < (1-stanleyWilf1324*z)⁻¹ := inv_pos.mpr (sub_pos.mpr hl)
  have h : 0 < 1+t := by positivity
  have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h)
    (show 0 ≤ (m*n+m*n:ℝ) by positivity)
  rw [cost,border]
  refine ⟨by positivity,?_⟩
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [k]

theorem column_test [Fintype α] (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {B : Prices ι} {e : ι} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Code → ι → ℝ, (∀ p, B.Row (Cuts.rate g) (den g r) p (M p)) →
      ∀ t : ℝ, 0 ≤ t → ∀ m, ∃ H : Row α m → ℝ, (∀ x, 0 < H x) ∧
        ∀ x, (∑ y, priced B M (Cuts.rate g) (den g r) (t*δ) (bottom f x) (top f y) *
          columnMass f (Cuts.rate g) a b y * H y) ≤ cost (Cuts.rate g) t m (a+b) * H x := by
  obtain ⟨δ,hd,le⟩ := priced_le f h hf hr hl test empty pos
  refine ⟨δ,hd,?_⟩
  intro M hm t ht m
  let V := (1-stanleyWilf1324*Cuts.rate g)⁻¹
  have hv : 0 < V := inv_pos.mpr (sub_pos.mpr hl)
  refine Transfer.Walk.positive_test (A := V^2)
    (column_pos f (positive hr).1 a b)
    (K := fun x y ↦ priced B M (Cuts.rate g) (den g r) (t*δ) (bottom f x) (top f y))
    (fun _ _ ↦ priced_nn hr hm (mul_nonneg ht hd.le) _ _) (by positivity) (by positivity) ?_
  intro n
  refine (le M hm t ht m n).trans_eq ?_
  rw [pow_add,pow_mul,mul_pow]
  unfold V
  ring

end
end Domino.Motif.Column

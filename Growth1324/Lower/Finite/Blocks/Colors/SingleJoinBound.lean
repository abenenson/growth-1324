module

public import Growth1324.Lower.Finite.Blocks.Colors.OneSidedSamples

/-! # A single delayed interface versus the permutation upper bound

Separate reference domination on each side and a common column
projection let the potential cancel exactly. The only terms growing
with the number of units are the tunable deletion charge, the
credits, the explicit length errors and the individual pair gains.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Finset Real
noncomputable section

variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
variable {g a b : ℕ} {r : ℝ} {B : Prices ι}

def View.Visible {k m : ℕ} (A : Reverse.Stream α k) (x : View α (Row γ m) ι) :=
  ∀ i < k, ∀ ⦃u v⦄, A.past (i+1) u = A.past (i+1) v →
    (x.word u)[x.delay u+i]? = (x.word v)[x.delay v+i]?

theorem one_edge (f : γ → Pair) (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : ι} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Code → ι → ℝ, (∀ p, B.Row (Cuts.rate g) (den g r) p (M p)) →
      ∀ t : ℝ, 0 < t → t*δ ≤ 1 → ∀ (m k : ℕ) (α β : Type) [Fintype α] [Fintype β]
        (A : Reverse.Stream α k) (D : Reverse.Stream β k)
        (x : View α (Row γ m) ι) (y : View β (Row γ m) ι)
        (p : Row γ m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        x.Dom A (Cuts.rate g) (den g r) M p (bottom f) →
        y.Dom D (Cuts.rate g) (den g r) M (columnMass f (Cuts.rate g) a b) (top f) →
        x.Visible A → y.Visible D →
        (∀ G : Row γ m → ℝ, (∑ i, A.mass i * G (x.key i)) = ∑ j, D.mass j * G (y.key j)) →
        ∀ c : ℝ, 0 ≤ c → c < 16/15 →
          (∑ i, A.mass i * x.net (t*δ) k i) + (∑ j, D.mass j * y.net (t*δ) k j) +
            Reverse.revenue A D c (directScore x y B k) ≤
            border (Cuts.rate g) + 2*m*((a+b:ℕ):ℝ)*t := by
  obtain ⟨δ,hd,get⟩ := column_test f h hf hr hl test empty pos
  refine ⟨δ,hd,?_⟩
  intro M hm t ht hs m k α β _ _ A D x y p hp htot hx hy vx vy same c hc hu
  obtain ⟨H,hH,pay⟩ := get M hm t ht.le m
  have bnd := projected A D x y hr hm (mul_pos ht hd) hs hp htot
    (fun _ ↦ (column_pos f (positive hr).1 a b _).le) hx hy hH pay
  obtain ⟨hC,hlog⟩ := price_growth hl ht.le m (a+b)
  refine le_trans ?_ hlog
  refine Reverse.balance A D c hc hu hC _ _ _ ?_ ?_
    (fun i ↦ hH (x.key i)) (fun j ↦ hH (y.key j)) (same (fun i ↦ log (H i))) bnd
  · intro i hi j u v he
    simp only [directScore,scoreAt,vx i hi he]
  · intro i hi j u v he
    rw [show k-i = k-1-i+1 by omega] at he
    unfold directScore scoreAt
    rw [vy (k-1-i) (by omega) he]

end
end Domino.Motif.Column

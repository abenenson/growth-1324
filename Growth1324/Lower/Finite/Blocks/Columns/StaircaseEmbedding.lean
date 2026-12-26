module

public import Growth1324.Lower.Finite.Blocks.Columns.ReflectedPairs

/-! # Embedding the columns in the staircase transfer

The image tile remembers the physical upper and lower forests. Every
interface therefore uses the full joint series on precisely the two
lists supplied by the column construction.
-/
@[expose] public section
namespace Domino.Motif.Column
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Context Forest Transfer Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

variable {α : Type} {a b m n g : ℕ} {r : ℝ} (f : α → Pair)

abbrev Row (α : Type) (m : ℕ) := Fin m → α × α

def top (w : Row α m) := side f (List.ofFn w)

def bottom (w : Row α m) := side f (flipSide (List.ofFn w))

def columnMass (z : ℝ) (a b : ℕ) (w : Row α m) :=
  ∏ i, (z^(a+b) * shuffles (f (w i).1)) * (z^(a+b) * shuffles (f (w i).2))

def realize (h : Sized f a b) (w : Row α m) : Tile (m*(a+b)) :=
  let l := List.ofFn w
  (cell (stack f l).1 ((lengths f h l).1.trans (by simp [l,widthAt])),
    Domino.mirror (cell (stack f l).2 ((lengths f h l).2.trans (by simp [l,widthAt]))))

theorem realize_inj (h : Sized f a b) (hf : Function.Injective f) :
    Function.Injective (realize f h (m := m)) := by
  intro v w e
  have j := congrArg Prod.fst e
  simp only [realize] at j
  have k := congrArg (fun p ↦ Domino.mirror p.2) e
  simp only [realize,Domino.mirror_twice] at k
  exact List.ofFn_injective (stack_inj f h hf (by simp)
    (Prod.ext (cell_inj j) (cell_inj k)))

theorem exposed (p : Forest) (h : nodes p = n) :
    profile (Domino.mirror (cell p h)) = code p.mirror := by
  rw [← cell_mirror]
  exact (show ∀ n, ∀ q : Forest, ∀ t : nodes q = n, profile (cell q t) = code q from
    fun N q t ↦ by subst N; rfl) _ _ _

theorem faces (h : Sized f a b) (w : Row α m) :
    profile (realize f h w).2 = code (combine (bottom f w)) ∧
    profile (Domino.mirror (realize f h w).1) = code (combine (top f w)) := by
  rw [top,bottom,lower,upper]
  simp only [realize,exposed,and_self]

theorem dimensions (h : Sized f a b) (w : Row α m) :
    nodes (combine (bottom f w)) = m*(a+b) ∧ nodes (combine (top f w)) = m*(a+b) := by
  have e := lengths f h (List.ofFn w)
  rw [top,bottom,lower,upper]
  simp [nodes_mirror,e,widthAt]

theorem tile_eq (p : Pair) (x : nodes p.1 = n) (y : nodes p.2 = n) (z : ℝ) :
    tile z (cell p.1 x, Domino.mirror (cell p.2 y)) = z^n * z^n * shuffles p := by
  simp only [tile,← cell_mirror,layouts,Context.ways]

theorem column_le (h : Sized f a b) {z : ℝ} (hz : 0 ≤ z) (w : Row α m) :
    columnMass f z a b w ≤ tile z (realize f h w) := by
  have le := stack_le f (List.ofFn w)
  rw [List.map_ofFn,Fin.prod_ofFn] at le
  rw [realize,tile_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left le (by positivity))
  simp only [columnMass,count,Function.comp_apply,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm (a+b) m]
  ring

abbrev Interface := List Forest → List Forest → ℝ

def weightAt (z : ℝ) (a b : ℕ) (K : Interface) (v : Fin (n+1) → Row α m) :=
  (∏ i, columnMass f z a b (v i)) *
    ∏ i : Fin n, K (bottom f (v i.castSucc)) (top f (v i.succ))

def physicalK (z : ℝ) : Interface :=
  fun l k ↦ joint z (code (combine l)) (code (combine k))

theorem frame_le [Fintype α] (h : Sized f a b) (hf : Function.Injective f)
    (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1) (m n : ℕ) :
    ∑ v : Fin (n+1) → Row α m, weightAt f (Cuts.rate g) a b (physicalK (Cuts.rate g)) v ≤
      ((1-stanleyWilf1324*Cuts.rate g)⁻¹)^(3*n+2) := by
  have hz := (positive hr).1.le
  have nn (p q : Code) : 0 ≤ joint (Cuts.rate g) p q :=
    tsum_nonneg fun _ ↦ by positivity
  refine le_trans ?_ (full_le hr hl (m*(a+b)) n)
  have inj : Function.Injective (fun v : Fin (n+1) → Row α m ↦ fun i ↦ realize f h (v i)) :=
    fun _ _ e ↦ funext fun i ↦ realize_inj f h hf (congrFun e i)
  unfold full span
  apply sum_le_sum_of_injOn _ inj.injOn
  · exact fun _ _ ↦ mem_univ _
  · intro v _
    simp only [weightAt,physicalK,(faces f h _).1,(faces f h _).2]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ nn _ _)
    exact prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ by unfold shuffles; positivity)
      (fun _ _ ↦ column_le f h hz _)
  · intro v _ _
    exact mul_nonneg (prod_nonneg fun _ _ ↦ by unfold tile; positivity)
      (prod_nonneg fun _ _ ↦ nn _ _)

end
end Domino.Motif.Column

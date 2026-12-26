module

public import Growth1324.Lower.Finite.Blocks.PrescribedCuts

/-! # Piecewise colored sums inside physical connectors

Visit all piece boundaries, retaining separate stops in the pieces.
The lists of resulting blocks concatenate in generation order and
are paired in reverse, even across mismatched piece boundaries.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Motif.Context
noncomputable section

def parts (z d : ℝ) : List Forest → Test → ℝ
  | [], F => F []
  | a::l, F => partition z d (nodes a) (code a)
      (fun xs ↦ parts z d l (fun ys ↦ F (xs ++ ys)))

variable {g : ℕ} {r : ℝ}

theorem dec_parts (hr : SmallRoot g r) (l : List Forest) (xs : List Code)
    (F : List Code → Test) :
    decorate (rate g) (den g r) xs (fun w ↦ parts (rate g) (den g r) l (F w)) =
      parts (rate g) (den g r) l
        (fun y ↦ decorate (rate g) (den g r) xs (fun w ↦ F w y)) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    simp only [parts]
    rw [dec_partition hr _ _ _ (fun w u ↦
      parts (rate g) (den g r) l (fun v ↦ F w (u ++ v)))]
    apply congrArg (partition _ _ _ _)
    funext u
    exact ih (fun w v ↦ F w (u ++ v))

theorem dec_append (hr : SmallRoot g r) (xs ys : List Code) (F : Test) :
    decorate (rate g) (den g r) xs (fun u ↦ decorate (rate g) (den g r) ys
      (fun v ↦ F (u ++ v))) = decorate (rate g) (den g r) (xs ++ ys) F := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,decorate,decorate,← ih]
    simp only [List.cons_append]
    apply congrArg (decorate _ _ _)
    funext w
    exact (dec_act hr ys a (fun v c ↦ F (c :: (w ++ v)))).symm

theorem visits_parts (hr : SmallRoot g r) (l : List Forest) (F : Test) :
    visits (rate g) (den g r) l F = parts (rate g) (den g r) l
      (fun xs ↦ decorate (rate g) (den g r) xs F) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [visits,parts,partition_eq hr (code_whole a).1 (code_length a).le]
    apply congrArg (partition _ _ _ _)
    funext xs
    simp_rw [ih]
    rw [dec_parts hr l xs (fun u ys ↦
      decorate (rate g) (den g r) ys (fun v ↦ F (u ++ v)))]
    simp only [dec_append hr]

theorem parts_mono (hr : SmallRoot g r) (l : List Forest) {F G : Test}
    (h : ∀ w, F w ≤ G w) :
    parts (rate g) (den g r) l F ≤ parts (rate g) (den g r) l G := by
  induction l generalizing F G with
  | nil => exact h _
  | cons _ _ ih => exact partition_mono hr _ _ (fun _ ↦ ih fun _ ↦ h _)

theorem parts_joint (hr : SmallRoot g r) (l k : List Forest) :
    parts (rate g) (den g r) l (fun xs ↦ parts (rate g) (den g r) k
        (zipped (paired (rate g) (den g r)) ((rate g)⁻¹ / den g r) xs)) ≤
      joint (rate g) (code (combine l)) (code (combine k)) := by
  refine le_trans ?_ (visits_joint hr l k)
  rw [visits_parts hr]
  refine parts_mono hr l fun xs ↦ ?_
  simp_rw [visits_parts hr]
  rw [dec_parts hr k xs (fun u ys ↦ decorate (rate g) (den g r) ys
    (align (rate g) (den g r) u))]
  exact parts_mono hr k fun ys ↦ (reduce_marks hr xs ys).symm.le

theorem pieces_paid {ι : Type} [Fintype ι] {b : Prices ι}
    (hr : SmallRoot g r) (test : b.Checked (rate g) (den g r)) (M N : Code → ι → ℝ)
    (hm : ∀ a, b.Row (rate g) (den g r) a (M a))
    (hn : ∀ a, b.Row (rate g) (den g r) a (N a)) (l k : List Forest) :
    parts (rate g) (den g r) l (fun xs ↦ parts (rate g) (den g r) k
        (zipped (fun a c ↦ b.charge (M a) (N c)) 1 xs)) ≤
      joint (rate g) (code (combine l)) (code (combine k)) := by
  refine le_trans ?_ (parts_joint hr l k)
  have le : 1 ≤ (rate g)⁻¹ / den g r := by
    rw [le_div_iff₀ (positive hr).2,one_mul,den_eq hr]
    exact sub_le_self _ (Wider.edge_nn _ _)
  refine parts_mono hr l fun xs ↦ parts_mono hr k fun ys ↦
    along_le ?_ (fun a c ↦ Prices.pays hr test (hm a) (hn c)) zero_le_one le xs.reverse ys
  intro a c
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg ((hm a).nn hr i) ((hn c).nn hr j)) (Real.exp_pos _).le

end
end Domino.Checker.Direct.Cuts.Jump

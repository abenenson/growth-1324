module

public import Growth1324.Lower.Finite.Jumps.WeightedMarks
public import Growth1324.Lower.Finite.Blocks.RepresentativePrices

/-! # From physical connectors to reverse-paired blocks

Summing the two marks of each matched block produces exactly its
paired score. All ordinary intervals in a block are included once.
Thus any nonnegative block comparison can be used inside the
connector. The bound uses endpoint weight 1 ≤ (rate g)⁻¹ / den g r.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real
noncomputable section

variable {p q : Code} {g : ℕ} {r : ℝ}

def zipped (J : Kernel) (B : ℝ) (xs ys : List Code) :=
  along J B xs.reverse ys

def blocksWith (z d : ℝ) (J : Kernel) (B : ℝ) (p q : Code) :=
  partition z d p.length p (fun xs ↦ partition z d q.length q (zipped J B xs))

theorem act_zero (hr : SmallRoot g r) (p : Code) :
    act (rate g) (den g r) p (fun _ ↦ 0) = 0 := by simp [action_eq hr]

theorem act_pair (hr : SmallRoot g r) (p q : Code) (K : ℝ) :
    act (rate g) (den g r) p (fun a ↦ act (rate g) (den g r) q
      (fun b ↦ interaction (rate g) (den g r) a b * K)) =
      paired (rate g) (den g r) p q * K := by
  simp only [paired,action_eq hr,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

theorem reduce_marks (hr : SmallRoot g r) (xs ys : List Code) :
    decorate (rate g) (den g r) xs (fun u ↦
      decorate (rate g) (den g r) ys (align (rate g) (den g r) u)) =
    zipped (paired (rate g) (den g r)) ((rate g)⁻¹ / den g r) xs ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp [decorate,align,zipped,along,act_zero hr,dec_zero hr]
  | append_singleton xs a ih =>
    rw [dec_snoc]
    cases ys with
    | nil => simp [decorate,align,zipped,along,act_zero hr,dec_zero hr]
    | cons b ys =>
      simp only [decorate,align,List.reverse_append,List.reverse_singleton,
        List.singleton_append,along,dec_act hr,dec_mul hr]
      rw [act_pair hr]
      simp only [zipped,List.reverse_append,List.reverse_singleton,List.singleton_append,along]
      exact congrArg (_ * ·) (ih ys)

theorem full_blocks (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    joint (rate g) p q = blocksWith (rate g) (den g r)
      (paired (rate g) (den g r)) ((rate g)⁻¹ / den g r) p q := by
  rw [← match_joint hr hp hq,matched,partition_eq hr hp.1 le_rfl,blocksWith]
  apply congrArg (partition _ _ _ _)
  funext xs
  simp only [partition_eq hr hq (le_refl q.length)]
  rw [dec_partition hr _ _ _ (fun u ys ↦ decorate (rate g) (den g r) ys
    (align (rate g) (den g r) u))]
  exact congrArg (partition _ _ _ _) (funext (reduce_marks hr xs))

theorem along_nn {K : Kernel} {B : ℝ} (hk : ∀ a b, 0 ≤ K a b) (hb : 0 ≤ B)
    (xs ys : List Code) : 0 ≤ along K B xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [along,hb]
  | cons x xs ih =>
    cases ys with
    | nil => exact le_rfl
    | cons y ys => exact mul_nonneg (hk _ _) (ih ys)

theorem along_le {J K : Kernel} {A B : ℝ} (hj : ∀ a b, 0 ≤ J a b)
    (h : ∀ a b, J a b ≤ K a b) (ha : 0 ≤ A) (hab : A ≤ B)
    (xs ys : List Code) : along J A xs ys ≤ along K B xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [along,hab]
  | cons x xs ih =>
    cases ys with
    | nil => exact le_rfl
    | cons y ys => exact mul_le_mul (h _ _) (ih ys) (along_nn hj ha _ _) ((hj _ _).trans (h _ _))

theorem blocks_le (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) {J : Kernel}
    (hj : ∀ a b, 0 ≤ J a b) (h : ∀ a b, J a b ≤ paired (rate g) (den g r) a b) :
    blocksWith (rate g) (den g r) J 1 p q ≤ joint (rate g) p q := by
  rw [full_blocks hr hp hq,blocksWith,blocksWith]
  have le : 1 ≤ (rate g)⁻¹ / den g r := by
    rw [le_div_iff₀ (positive hr).2,one_mul,den_eq hr]
    exact sub_le_self _ (Wider.edge_nn _ _)
  exact partition_mono hr _ _ fun xs ↦ partition_mono hr _ _ fun ys ↦
    along_le hj h zero_le_one le xs.reverse ys

theorem colored_le {ι : Type} [Fintype ι] {b : Prices ι}
    (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q)
    (test : b.Checked (rate g) (den g r)) (M N : Code → ι → ℝ)
    (hm : ∀ a, b.Row (rate g) (den g r) a (M a))
    (hn : ∀ a, b.Row (rate g) (den g r) a (N a)) :
    blocksWith (rate g) (den g r) (fun a c ↦ b.charge (M a) (N c)) 1 p q ≤
      joint (rate g) p q := by
  refine blocks_le hr hp hq ?_ (fun a c ↦ Prices.pays hr test (hm a) (hn c))
  intro a c
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg ((hm a).nn hr i) ((hn c).nn hr j)) (exp_pos _).le

end
end Domino.Checker.Direct.Cuts.Jump

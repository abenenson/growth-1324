module

public import Growth1324.Lower.JoiningCell.ForestKernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The forest series is the checked solution

Upper bound each finite layer by the solution, using smaller forests
for the root split and shorter prefixes for idle gaps. In the other
direction, every finite expansion is covered by a finite layer.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Finset Forest Values Filter Topology
noncomputable section
variable {g k : ℕ} {r : ℝ} {a b : Code}

private theorem upper_nonempty (hr : SmallRoot g r)
    (ih : (mass g (layer k)).Below (solution g r)) (ha : Normal a) (ne : a ≠ [])
    (hb : Whole b) :
    (mass g (layer (k+1))).last a b ≤ (solution g r).last a b := by
  have e := (solved (solves g r) hr a b ha hb).2
  simp only [expand,ite_eq_right ne] at e
  refine (mono g (layer_upper k) a b ha hb).2.trans ?_
  rw [expose g _ ha ne,e]
  exact div_le_div_of_nonneg_right (raw_mono (mass_pos _ _) (positive hr) ih ha hb)
    (Nat.cast_nonneg _)

private theorem upper_origin (hr : SmallRoot g r)
    (ih : (mass g (layer k)).Below (solution g r)) :
    (mass g (layer (k+1))).total [] [] ≤ (solution g r).total [] [] := by
  refine (mono g (layer_upper k) _ _ whole_nil.1 whole_nil).1.trans ?_
  rw [origin]
  refine le_trans ?_ (solved (solves g r) hr).base.1.symm.le
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_self_le_mul_self (mass_pos _ _ _ _).1 (ih _ _ whole_nil.1 whole_nil).1)
    (Nat.cast_nonneg _)) _

theorem upper (hr : SmallRoot g r) (k : ℕ) :
    (mass g (layer k)).Below (solution g r) := by
  induction k with
  | zero =>
    intro a b _ _
    simpa [layer,mass] using positive hr a b
  | succ k ih =>
    have one (a b : Code) (ha : Normal a) (hb : Whole b) (baseCase :
        (mass g (layer (k+1))).total [] b ≤ (solution g r).total [] b) :
        (mass g (layer (k+1))).total a b ≤ (solution g r).total a b := by
      induction n : a.length using Nat.strong_induction_on generalizing a with
      | ind n smaller =>
        by_cases ne : a = []
        · subst a; exact baseCase
        rw [accum ha ne,(solves g r).accum a b ne]
        exact add_le_add (smaller _ ((prev_short ne).trans_eq n) (prev a) (ha.take _) rfl)
          (upper_nonempty hr ih ha ne hb)
    intro a b ha hb
    have e : (mass g (layer (k+1))).total [] b ≤ (solution g r).total [] b := by
      rw [flip,(solves g r).flip]
      exact one b [] hb.1 whole_nil (upper_origin hr ih)
    refine ⟨one a b ha hb e,?_⟩
    by_cases ne : a = []
    · subst a
      rw [base,(solves g r).null]
      exact e
    exact upper_nonempty hr ih ha ne hb

theorem enlarged (g k : ℕ) :
    ((mass g (layer k)).expand g).Below (mass g (layer (k+k+1))) := by
  intro a b ha hb
  have sub := mono g (square_upper k)
  have lift := mono g (layer_sub (by omega : k ≤ k+k+1))
  simp only [expand]
  split
  · subst a
    rw [base]
    suffices (mass g (layer k)).edge g b ≤ (mass g (layer (k+k+1))).total [] b from
      ⟨this,this⟩
    unfold edge
    split
    · subst b
      rw [← origin]
      exact (sub _ _ whole_nil.1 whole_nil).1
    rw [flip g (k+k+1)]
    exact (lift b [] hb.1 whole_nil).1
  · rename_i ne
    have h := (sub a b ha hb).2
    rw [expose _ _ ha ne] at h
    rw [accum ha ne g (layer (k+k+1))]
    exact ⟨add_le_add (lift _ _ (ha.take _) hb).1 h,h⟩

theorem lower (g n : ℕ) : ∃ k, (level g n).Below (mass g (layer k)) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ ↦ mass_pos _ _ _ _⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+k+1,?_⟩
    intro a b ha hb
    have h := expand_mono (g := g) (level_pos g n) (mass_pos _ _) hk a b ha hb
    have e := enlarged g k a b ha hb
    exact ⟨h.1.trans e.1,h.2.trans e.2⟩

theorem series (hr : SmallRoot g r) (ha : Normal a) (hb : Whole b) :
    HasSum (fun f : Forest ↦ term g f (allAt a f.mirror) (allAt b f))
      ((solution g r).total a b) := by
  let F := fun f : Forest ↦ term g f (allAt a f.mirror) (allAt b f)
  have hf : 0 ≤ F := fun f ↦ nonneg _ _ _ _
  have h (s : Finset Forest) : ∑ f ∈ s, F f ≤ (solution g r).total a b := by
    have hs : s ⊆ layer (s.sup nodes + 1) :=
      fun _ e ↦ mem_layer.mpr (Nat.lt_succ_of_le (le_sup e))
    exact (mono g hs a b ha hb).1.trans (upper hr _ a b ha hb).1
  have hs := summable_of_sum_le hf h
  have le : (solution g r).total a b ≤ ∑' f, F f := by
    refine le_of_tendsto (level_tendsto hr a b ha hb).1 (Eventually.of_forall fun i ↦ ?_)
    obtain ⟨k,hk⟩ := lower g i
    exact (hk a b ha hb).1.trans (hs.sum_le_tsum (layer k) (fun x _ ↦ hf x))
  exact (hs.tsum_le_of_sum_le h).antisymm le ▸ hs.hasSum

end
end Domino.Checker.Direct.Cuts

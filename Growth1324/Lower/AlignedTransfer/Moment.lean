module

public import Growth1324.Lower.AlignedTransfer.Product

@[expose] public section

/-! Distribute the update inside the Y moment, keeping the true block fixed.
The sum over potentially infinitely many supported indices has finite support. -/
namespace Growth1324.Lower.AlignedTransfer
open BlockRenewal TreeGaps DecoratedStacks
noncomputable section
variable {D : Library} {J I : Index D}

theorem index_length (I : Index D) : I.val.length ≤ D.m := by
  have h := List.length_le_sum_of_one_le (I.val.map D.order) (by
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact D.pos a)
  rw [List.length_map] at h
  exact h.trans I.property.2.1

/-- A supported input ensures that the joint forest is a genuine true block. -/
def blockOf (z : Joint D J.val I.val) : Block D := by
  have e : (z.x.map Selection.tree).length = I.val.length := by
    rw [List.length_map]
    simpa only [List.length_map] using congrArg List.length z.input
  exact ⟨z.x.map Selection.tree, List.ne_nil_of_length_pos
    (e.symm ▸ List.length_pos_of_ne_nil I.property.1), e.le.trans (index_length I), z.mem⟩

abbrev Both (J : Index D) := Σ y : AtIndex false J, Over true y.val.block

def inputOf (z : Both J) : Index D := z.2.val.index

/-- Respect the two different orientations and both outer support witnesses. -/
def readings (J I : Index D) : Joint D J.val I.val ≃ Fiber (inputOf (J := J)) I where
  toFun z :=
    ⟨⟨⟨⟨z.y,blockOf (J := J) (I := I) z,J,z.same.symm,z.output⟩,rfl⟩,
      ⟨⟨z.x,blockOf (J := J) (I := I) z,I,rfl,z.input⟩,rfl⟩⟩,rfl⟩
  invFun z := by
    let y := z.val.1.val
    let x := z.val.2.val
    have h : x.block = y.block := z.val.2.property
    have f : x.index = I := z.property
    have g : y.index = J := z.val.1.property
    exact ⟨x.marks,y.marks,by rw [x.trees, h, y.trees],
      by rw [x.trees]; exact x.block.property.2.2,
      x.stats.trans (congrArg Subtype.val f),y.stats.trans (congrArg Subtype.val g)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨⟨y,F,K,ey,sy⟩,hy⟩,⟨⟨x,G,L,ex,sx⟩,hx⟩⟩,h⟩
    change K = J at hy
    change G = F at hx
    change L = I at h
    subst K G L
    obtain ⟨F,hF⟩ := F
    change x.map Selection.tree = F at ex
    subst F
    rfl

def bill (r : ℝ) (α : Index D → ℝ) (z : Both J) :=
  B r z.1.val.block.val * α (inputOf z)

theorem both_sum (r : ℝ) (α : Index D → ℝ) (J : Index D) :
    (∑' z : Both J, bill r α z) = moment (update r α) J := by
  rw [Summable.tsum_sigma Summable.of_finite, moment]
  apply tsum_congr
  intro y
  rw [update, ← tsum_mul_left]
  rfl

theorem fiber_sum (r : ℝ) (α : Index D → ℝ) (J I : Index D) :
    (∑' z : Fiber (inputOf (J := J)) I, bill r α z.val) =
      tensor (T D r) J.val I.val * α I := by
  rw [← (readings J I).tsum_eq, ← joint_sum, ← tsum_mul_right]
  rfl

/-- Exact transfer without a finite-shape assumption or a sign restriction. -/
theorem moment_hasSum (r : ℝ) (α : Index D → ℝ) (J : Index D) :
    HasSum (fun I : Index D => tensor (T D r) J.val I.val * α I)
      (moment (update r α) J) := by
  have h : Summable (fun z : Both J => bill r α z) := Summable.of_finite
  have e := h.hasSum.tsum_fiberwise inputOf
  rw [both_sum] at e
  exact (funext (fiber_sum r α J)) ▸ e

/-- Matrix action with output and input ranging over the very same support. -/
def applyKernel (K : List D.shape → List D.shape → ℝ) (α : Index D → ℝ) (J : Index D) :=
  ∑' I : Index D, K J.val I.val * α I

theorem moment_update (r : ℝ) (α : Index D → ℝ) :
    moment (update r α) = applyKernel (tensor (T D r)) α :=
  funext fun J => (moment_hasSum r α J).tsum_eq.symm

end
end Growth1324.Lower.AlignedTransfer

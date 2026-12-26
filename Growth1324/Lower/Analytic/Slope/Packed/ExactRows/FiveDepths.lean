module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.DepthsFromOneTest
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.LowOrders
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.HighOrders
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.ScaledState
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.FullParent
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.GateTest
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.VectorCovers
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.PackedSteps

/-! # The packed evaluator at the depths 0 to 4

`nil_check` proves the closed Boolean equation that
`Growth1324.Lower.Analytic.Slope.Packed.ExactRows.DepthsFromOneTest` takes as a premise. So the theorems about the depths
need `PackLaws`. `env_cells` and `env_full` also require `scaleData.check 18 = true`. The axis line and promoted rows are outside this module. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 8192

theorem nil_check : NilCheck := by
  refine Nil.nil_ok_of (fun j hj ↦ ?_) Nil.red_state Nil.red_parent Nil.red_gate Nil.red_covers Nil.red_rest
  rcases Nat.lt_or_ge j 14 with lt|ge
  · exact Strict.ordersS_iff Nil.red_orders_low j (Nat.zero_le j) (by omega)
  exact Strict.ordersS_iff Nil.red_orders_high j ge (by omega)

/-- EVERY CONSTANT OF THE THREE ANCHOR SITES THAT AN EXACT LABEL USES, with the empty labels at the depths, the lengths
at the two zeros and the interval cells around them. -/
theorem env_cells (P : PackLaws) (ok : scaleData.check 18 = true) :
    ∃ S : Sites, S.n = 19 ∧ S.nf = 19 ∧ S.nd = 1 ∧ Holds scaleData.flat.cell S.f ∧
      Holds scaleData.deep.cell S.d ∧ siteDiv none τ S.f = 0 ∧ siteDiv (some 0) τ S.d = 0 ∧ EnvRel S env ∧
        NilsRel S env := by
  obtain ⟨S,h⟩ := env_sites P ok
  exact ⟨S,h.n,h.nf,h.nd,h.flatCell,h.deepCell,h.flatZero,h.deepZero,h.rel,nils_of P ok nil_check h⟩

/-- The same without the lengths at the two zeros and without their cells. -/
theorem env_full (P : PackLaws) (ok : scaleData.check 18 = true) :
    ∃ S : Sites, S.n = 19 ∧ siteDiv none τ S.f = 0 ∧ siteDiv (some 0) τ S.d = 0 ∧ EnvRel S env ∧
      NilsRel S env := by
  obtain ⟨S,n,_,_,_,_,f,d,H,N⟩ := env_cells P ok
  exact ⟨S,n,f,d,H,N⟩

/-- EVERY SUFFIX OF EVERY EXACT LABEL WITH AT MOST 18 VERTICES, without a depth and at the depths 0 to 4. `mn` lists the
undepthed sites and must enable `r` for that claim. The depth claim needs `m.r`, disabled `m.f`, and `m.d → mn.d`. -/
theorem label_suffixes (P : PackLaws) : ∃ S : Sites, S.n = 19 ∧ siteDiv none τ S.f = 0 ∧
    siteDiv (some 0) τ S.d = 0 ∧ EnvRel S env ∧ NilsRel S env ∧ ∀ (mn m : Use) (u : Forest), nodes u ≤ 18 →
      let L := rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u
      forestOf L = u ∧
        (mn.r = true → ∀ bs, Tails S mn none L (runs env mn (kid env mn .nil).T L bs)) ∧
          (m.r = true → m.f = false → (m.d = true → mn.d = true) → ∀ d < 5, ∀ bs,
            Tails S m (some d) L (runs env m (env.nils.getD d noQuad) L bs)) :=
  label_suffixes_of P nil_check

end
end Domino.Motif.Eight.Arith.Pack

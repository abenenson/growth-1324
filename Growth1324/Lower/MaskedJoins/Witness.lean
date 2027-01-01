module

public import Growth1324.Lower.MaskedJoins.Model
public import Growth1324.Lower.VectorSupport

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.Data
open TreeGaps BlockRenewal AlignedTransfer EndpointTransfer VectorSupport Filter Topology
noncomputable section
variable {B : Library} {L : ReadingMap B} {p : ℝ} (D : Data L p)

/-- The remaining endpoint assumptions concern true trees and their
selection counts. They contain no claim about primitive sums. -/
structure Expansion where
  alphabet : Set Tree
  full : ∀ J : Index B, ∀ d ∈ J.val, Full B alphabet d
  column : ∀ J : Index B, ∀ d ∈ J.val,
    HasSum (fun z : JointPick B alphabet d => DecoratedStacks.B p [z.val.2.tree])
      (entry D.limit d B.single)

theorem limit_nn (up : p < 1) : 0 ≤ D.limit := by
  intro k
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (D.entries k)
    (fun i => (D.samples i).nonneg up k)

variable [Finite (Index B)] (hp : PriceOK (1-p))

theorem domain {t : Table B} {v : Values B} (z : (t,v) ∈ (D.approx hp).domain) :
    0 ≤ t ∧ Inside v := by
  refine ⟨?_,(L.inside hp).mp z.2⟩
  rcases z.1 with e | ⟨i,e⟩
  · change t = D.limit at e
    exact e.symm ▸ D.limit_nn (sub_pos.mp hp.1)
  · change t = (D.samples i).table at e
    exact e.symm ▸ (D.samples i).nonneg (sub_pos.mp hp.1)

theorem regular : (D.approx hp).Regular where
  nonneg t v h := by
    obtain ⟨n,a⟩ := D.domain hp h
    exact (L.ordered hp n a a le_rfl).1
  continuous := L.continuous hp (s := (D.approx hp).domain) (fun _ h => (D.domain hp h).2)
  singleton t v h := by
    obtain ⟨n,a⟩ := D.domain hp h
    change t (ss B) / (1 - (L.model hp).mass v) ≤ L.step hp t v (single B)
    exact (congrArg (fun x => t (ss B) / (1-x)) (L.mass_eq hp v)).trans_le
      (L.singleton hp n a)

theorem increasing_step : Increasing (D.approx hp) := by
  intro v w a b e
  exact (L.ordered hp (D.limit_nn (sub_pos.mp hp.1)) ((L.inside hp).mp a)
    ((L.inside hp).mp b) e).2

def support (X : D.Expansion) : Support (D.approx hp) where
  B := L.stage hp (D.samples 0)
  A := X.alphabet
  full := X.full
  K := entry D.limit
  ss := entry_key D.limit (ss B)
  column := X.column
  P := tensor (entry D.limit)
  nonneg J I := by
    have n : Lowering (entry D.limit) (entry D.limit) :=
      fun d a => ⟨entry_nn (D.limit_nn (sub_pos.mp hp.1)) d a,le_rfl⟩
    exact (n.product J.val I.val).1
  keeps _ _ _ _ := rfl
  Q := L.test
  legal := (D.samples 0).legal
  lone := L.lone
  seed := L.seed
  returnWord := L.feedback
  numerator := L.num hp
  includes w n u i := by
    have b := L.includes hp w n u i
    exact ⟨b.1,(L.change_alphabet (D.samples 0).alphabet p w i).trans_le b.2⟩
  step _ _ _ := rfl

end
end Growth1324.Lower.MaskedJoins.Data

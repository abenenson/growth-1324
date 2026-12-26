import Growth1324.Upper.Rounding.Error.DirectedSlack

/-! Typed clients. Neither the field errors nor the slack direction are inputs. -/
noncomputable section
namespace Folded.Error
open Contour Signed

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] {n : ℕ}
    (e : Site ≃ Fin n) (b : Scan.Bias) (a : State → ℕ) (Φ : Mat (Fin n) K)
    (hw : Parsed b a) (hk : Fintype.card K ≤ 26) (bound : ∀ i j, |Φ i j| ≤ 4)

include hw hk bound

/-- Fine and coarse tiers, allowing arbitrary signed feature values within the cap. -/
theorem reserve_lift_local (T : Mat (Fin 8 × K) (Fin 8 × K)) (H Z : Mat D (Fin 8 × K))
    (σ η : Vec (Fin 8 × K)) (V : Vec (Reserve n)) (h : Guard σ η)
    (hm : Fintype.card D + 8 * Fintype.card K ≤ 174)
    (X : Reserve n → D ⊕ (Fin 8 × K) → ℤ)
    (localOps : ∀ k, ReserveField e a Φ T (W (reserve 8 K) H η Z) k (fun i => X i k))
    (Y : Reserve n → ℤ) (U : Fin 8 × State → ℤ)
    (hc : ∀ i, Ceiling (V i) (Y i))
    (hu : Upper (Scan.reserveMachine e b) Y U (fun z => a z.2))
    (test : ∀ i, Test (X i) (rawSlack (Y i) (U (i.1,Scan.init e i.2)))) :
    Lift (reserve 8 K) H σ alpha (Scan.B e b) (slots Φ) T V := by
  refine reserve_checked e b a Φ T H Z σ η V h hw
    (fun i => mass_bound _ hk (bound i)) (by simpa using hm)
    X (fun i => rawSlack (Y i) (U (i.1,Scan.init e i.2))) localOps ?_ test
  exact lower_slack (Scan.reserveMachine e b) V Y U (fun z => a z.2)
    (fun z => parsed_weight b a hw z.2) hc hu (fun i => (i.1,Scan.init e i.2))
    (fun _ => Scan.combined e b _)

/-- The free path has one unshifted block and uses the same local products and tests. -/
theorem free_lift_local (T : Mat K K) (H Z : Mat D K) (σ η : Vec K) (V : Vec (Fin n))
    (h : Guard σ η) (hm : Fintype.card D + Fintype.card K ≤ 174)
    (X : Fin n → D ⊕ K → ℤ)
    (localOps : ∀ k, FreeField e a Φ T (W free H η Z) k (fun i => X i k))
    (Y : Fin n → ℤ) (U : State → ℤ) (hc : ∀ i, Ceiling (V i) (Y i))
    (hu : Upper (Scan.freeMachine e b) Y U a)
    (test : ∀ i, Test (X i) (rawSlack (Y i) (U (Scan.init e i)))) :
    Lift free H σ alpha (Scan.G e b) Φ T V := by
  refine free_checked e b a Φ T H Z σ η V h hw
    (fun i => mass_bound _ hk (bound i)) (by simpa using hm)
    X (fun i => rawSlack (Y i) (U (Scan.init e i))) localOps ?_ test
  exact lower_slack (Scan.freeMachine e b) V Y U a (parsed_weight b a hw) hc hu
    (Scan.init e) (fun _ => stable _)

end Folded.Error

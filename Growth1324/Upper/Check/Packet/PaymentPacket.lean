import Growth1324.Upper.Check.Packet.LayerPacket
import Growth1324.Upper.Check.Guards.PaymentSound

open StanleyWilf Walk Charge RootBinding Scan Contour PayCheck ExactGap
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace PaymentClient

theorem rates : alpha = 424128020 / 2^30 ∧
    y = (1000/11999) / (alpha*(1-alpha)) ∧
    0 < alpha ∧ alpha < 1 ∧ 0 < y ∧ (1-alpha)*y < 1 ∧
    alpha*(1-alpha)*y = 1000/11999 := by
  refine ⟨?_,rfl,constants⟩
  norm_num [alpha,A,Q]

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) {d : Tables} (b : Book n)
  (pass : PayCheck.check e q d b = true)

include pass

theorem pays (copy : ℕ → ℕ → Fin n → ℚ) (coarse : ℕ → Fin n → ℚ) :
    Payments e (bias q) (424128020 / 2^30) d
      (data b copy coarse).out (data b copy coarse).tag (heightQ b) := by
  rw [← rates.1]
  exact payments e q d b pass

theorem both :
    RootStep.PrefixPay (height (heightQ b)) (D d (outputQ b)) (RootBinding.label (tagQ b)) ∧
    RootStep.FreePay (height (heightQ b)) e (bias q) (D d (outputQ b)) alpha := by
  have pay := payments e q d b pass
  exact ⟨prefixPayment e (bias q) pay,
    freePayment e (bias q) constants.1 constants.2.1.le pay⟩

variable {g : Stack → ℚ} {p : Plan} {strict : Bool}
  {copy : ℕ → ℕ → Fin n → ℚ} {coarse : ℕ → Fin n → ℚ}
  (t : Tests (bias q) (heightQ b) g y)
  (copies : Copies p (data b copy coarse))
  (ok : Local e (bias q) alpha d p (data b copy coarse))
  (keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true)
  (starts : seeds d p = true)
  (spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12
    (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true)

include t copies ok keys starts spans

theorem finite (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (I i : ℝ) * (1000/11999 : ℝ) ^ i) ≤
      (1000/11999 : ℝ) / alpha := by
  have h := CoverageClient.indecomposables (T := data b copy coarse) e (bias q) constants.1 constants.2.1.le
    t (payments e q d b pass) copies ok keys starts spans N
  have eq : x alpha y = (1000/11999 : ℝ) := by
    rw [WalkClient.exact_cast,constants.2.2.2.2]
    norm_num
  rw [eq] at h
  exact h

theorem conditional : Bound 12 := by
  exact CoverageClient.conditional (T := data b copy coarse) e (bias q) constants.1 constants.2.1.le
    t (payments e q d b pass) copies ok keys starts spans
    constants.2.2.2.1 constants.2.2.2.2

end PaymentClient

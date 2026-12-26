import Growth1324.Upper.Check.Walks.BranchPayments

namespace PayHeader
open PayTab Sharded GlobalCheck BoundaryParts Assembly Coefficient

variable (x : Input) (T : TreeCache x)

def fixed : Prop :=
  (∀ t : Bool, header x.data.e (book x.data) (x.data.tiers t) = true) ∧
    ∀ j : Field, j ≠ 0 → j.val < 20 → x.transfer.V j = 0

theorem all_sites : Five x (PayBranch.treeSite x T) ↔
    ∀ i, atSite x (Hoist.cachedBook x (cache x T))
      (Scan.B x.data.e (ExactGap.bias x.data.q)) i = true := by
  rw [five_iff]
  exact forall_congr' fun i => by rw [PayBranch.at_eq]

theorem separate (c : Hoist.Cache x) : headers x c = true ↔ fixed x ∧
    ∀ i, atSite x (Hoist.cachedBook x c) (Scan.B x.data.e (ExactGap.bias x.data.q)) i = true := by
  unfold headers sitesOnce
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact and_assoc.symm
/-- The combined header check passes exactly when the fixed checks and all five tree-site windows pass. -/
theorem once_iff : PayBranch.once x T = true ↔ fixed x ∧ Five x (PayBranch.treeSite x T) := by
  rw [PayBranch.once,separate,all_sites]

end PayHeader

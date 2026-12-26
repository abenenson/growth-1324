import Growth1324.Upper.Check.Receipts.Receipts
import Growth1324.Shared.Bridges

/-! # The upper bound from separately checked receipts

Conditional. The record `GaugeMask.Evidence` collects the receipts of all the separate checks and
is an assumption. This file does not construct one and does not claim that one exists.
-/

open Filter Topology

namespace Growth1324

variable {p : Gauge.Packet} {T : Bool → BatchZ.TierK} {v : PayTab.TreeCache (Gauge.input p)}
  {C : PayShare.Columns} {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
  (receipts : GaugeMask.Evidence p T v C d cc cap ns)
include receipts

/-- If every receipt holds, any limit of the numbers `a n ^ (1 / n)` is at most 11.999. -/
theorem limit_le_of_receipts (L : ℝ)
    (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L ≤ 11999 / 1000 :=
  limit_le_of_exists (GaugeMask.endpoint p T v C receipts).2 lim

/-- If every receipt holds, any limit of the numbers `a n ^ (1 / n)` is less than 12. -/
theorem limit_lt_of_receipts (L : ℝ)
    (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L < 12 :=
  (limit_le_of_receipts receipts L lim).trans_lt (by norm_num)

end Growth1324

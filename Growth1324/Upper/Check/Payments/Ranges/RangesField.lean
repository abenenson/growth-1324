import Growth1324.Upper.Check.Production.Join.PacketTables
import Growth1324.Upper.Check.Payments.Ranges.PacketPremises
import Growth1324.Upper.Check.Payments.Ranges.AllSites

/-! The field `ranges` of `Checks (real Y) c` for the one `Y`: both tiers and all three jobs. -/

namespace RealTables
open PacketJoin PriceSlots

theorem sites_all (t : Bool) (i : ℕ) (hi : i < 16796) :
    SiteRule _root_.Tables.phi ((real Y).tier t).direct ((real Y).tier t).up ((real Y).tier t).fold
      ((packet (real Y)).sheets t).k ((packet (real Y)).sheets t).m i := by
  cases t
  · exact (direct_same fine_same).mpr (fine_sites i hi)
  · exact (direct_same coarse_same).mpr (coarse_sites i hi)

theorem full (t : Bool) (j : _) :
    PayBranch.Full (Gauge.bundle (packet (real Y))) (cache (real Y)) t j := by
  refine tier_full (range_form (real Y) t) (cache (real Y)) ?_ ?_ ?_ (range_cells (real Y) t)
    (row_cells t Y) ?_ ?_ (sites_all t) j
  · cases t <;> exact ⟨rfl,rfl⟩
  · exact real_wide Y t
  · cases t
    · exact ⟨rfl,rfl,rfl,rfl,(real_wide Y false).upBias⟩
    · exact ⟨rfl,rfl,rfl,rfl,(real_wide Y true).upBias⟩
  · cases t <;> decide
  · cases t <;> decide

/-- **The field `ranges`.** -/
theorem ranges : ∀ t j, ∀ k, k < BoundaryParts.count
    (RowSource.extent (Gauge.bundle (packet (real Y))) t j) →
      PayBranch.run (Gauge.bundle (packet (real Y))) (cache (real Y)) t j k = true :=
  fun t => ranges_of (full t)

end RealTables

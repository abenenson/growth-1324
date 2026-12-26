import Growth1324.Upper.Check.Basis.TierRule
import Growth1324.Upper.Check.Basis.StoredColumns
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The whole basis check of a real tier, 768 columns of 16,796 sites, with the major columns by
rule. Both tiers have 48 outputs and the same weights, so one test of the weights serves both. -/
namespace PriceBasis
open PayPack PayTab

/-- The real weights leave room in every column. This is the only evaluation. -/
theorem room_real : room (rule Tables.phi reserve 16796 48) size = true := by decide +kernel

theorem tier_check {C : PayShare.Columns} {b : PayCheck.Book 16796} (hc : BasisZ.Source C b)
    (hs : ∀ j, (C.phiThin j).2 = size j)
    (hφ : ∀ i j, b.φ i j = TableCodec.phi Tables.phi i.val j.val) :
    BasisZ.check (rule Tables.phi reserve 16796 48) C = true :=
  check_rule Tables.phi reserve (by decide) hc hs hφ room_real

open Gauge in
/-- One tier of the packed check given readiness, the payment precheck, matching sizes and features, 48 outputs and the stated basis rule. -/
theorem packed_real (p : Packet) (v : TreeCache (input p)) (C : PayShare.Columns) (t : Bool)
    (ready : Ready (input p) v) (pre : PaySite.pre (input p) v C = true)
    (hs : ∀ j, (C.phiThin j).2 = size j)
    (hφ : ∀ i j, signed (input p) v i j = TableCodec.phi Tables.phi i.val j.val)
    (outputs : (p.sheets t).l = 48)
    (form : (p.sheets t).basis = rule Tables.phi reserve 16796 (p.sheets t).l) :
    BasisZ.check (tables p t) C = true :=
  packed_of_pre p v C t Tables.phi reserve ready pre hs hφ form (by
    rw [outputs]
    exact room_real)

end PriceBasis

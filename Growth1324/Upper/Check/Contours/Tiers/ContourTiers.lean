import Growth1324.Upper.Check.Contours.Cursor.ContourChain
import Growth1324.Upper.Check.Contours.Tiers.TierWalk

/-! Reuse the validated contour for both tiers of exactly the same packet. -/
namespace Fused
open Folded.Order GlobalCheck Sharded ContourParts StanleyWilf Filter Topology

variable (x : Input) {d : Directory} {cap : ℕ} {ns : List ℕ}

def tiers : Bool :=
  let s := x.data
  Coefficient.shared (payBook s) s.tiers x.policy x.expansion &&
    Coefficient.factor (payBook s) (x.policy true) x.transfer &&
    decide (∀ t : Bool, packed s.e (book s) s.tree (s.tiers t) = true ∧
      Assembly.extraOK s.e s.q (s.tiers t) = true)

theorem validated (r : PacketReceipts x d cap ns) :
    check (book x.data) x.data.tree = true := by
  exact (ContourBinding.accepted (contour x r)).1
/-- Given the contour receipts, the combined tier test passes exactly when `tiersLeft` passes. -/
theorem tiersLeft_iff (r : PacketReceipts x d cap ns) :
    tiers x = true ↔ tiersLeft x = true := by
  simp only [tiers,tiersLeft,Bool.and_eq_true,decide_eq_true_eq,
    fun D => packed_iff x.data.e D (validated x r)]

theorem tier_at (ok : tiers x = true) (t : Bool) :
    packed x.data.e (book x.data) x.data.tree (x.data.tiers t) = true := by
  simp only [tiers,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (ok.2 t).1

theorem packet_sites (r : PacketReceipts x d cap ns) (ok : tiers x = true)
    (t : Bool) (i : Fin x.data.n) :
    let D := x.data.tiers t
    let l := trace x.data.tree (fun _ => D.pack.root) (next8 D.pack)
    ∃! j : Fin l.length, (l.get j).1 = Scan.init x.data.e i ∧ (l.get j).2 = D.word i := by
  have pass := tier_at x ok t
  rw [packed,decide_eq_true_eq] at pass
  exact exact_site _ _ _ _ _ (validated x r) pass.2.2.2.2.2.2 i

theorem guards_iff (pos : 0 < cap) :
    guards x = true ↔
      PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true ∧
      (∃ ns d, PacketReceipts x d cap ns) ∧
      Graph.Binding.Mask.seeds x.data.d x.data.p = true ∧ tiers x = true := by
  rw [ContourParts.guards_iff x pos]
  constructor
  · rintro ⟨pay,⟨ns,d,r⟩,seed,h⟩
    exact ⟨pay,⟨ns,d,r⟩,seed,(tiersLeft_iff x r).mpr h⟩
  rintro ⟨pay,⟨ns,d,r⟩,seed,h⟩
  exact ⟨pay,⟨ns,d,r⟩,seed,(tiersLeft_iff x r).mp h⟩

theorem endpoint (r : PacketReceipts x d cap ns)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true) (tier : tiers x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact ContourParts.endpoint x r pay seed ((tiersLeft_iff x r).mp tier)
    keys masks rows copies tags

end Fused

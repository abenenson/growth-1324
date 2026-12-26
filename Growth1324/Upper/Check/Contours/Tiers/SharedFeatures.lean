import Growth1324.Upper.Check.Contours.Tiers.FeatureTier

/-! Keep the checked feature vector through the policy, basis and transfer
checks. Payment, contour and graph evidence remain on the original packet. -/
namespace Hoist
open GlobalCheck Sharded ContourParts StanleyWilf Filter Topology

variable (x : Input) (c : Cache x) {d : Directory} {cap : ℕ} {ns : List ℕ}

def cachedBook : PayCheck.Book x.data.n :=
  let s := x.data
  ⟨signed c.values,s.out,s.label,s.h,s.tags,s.freeGauge,s.free⟩

def tiers : Bool :=
  let s := x.data
  let b := cachedBook x c
  Coefficient.shared b s.tiers x.policy x.expansion &&
    Coefficient.factor b (x.policy true) x.transfer &&
    decide (∀ t : Bool, packed s.e (book s) s.tree (s.tiers t) c.values (c.matrices t) = true ∧
      Assembly.extraOK s.e s.q (s.tiers t) = true)

theorem cached_eq (h : Receipts x c) : cachedBook x c = payBook x.data := by
  have eq : signed c.values = (payBook x.data).φ := by
    funext i j
    rw [signed,((receipts_iff x c).mp h).1]
    rfl
  unfold cachedBook
  rw [eq]
  rfl

theorem fused_iff (h : Receipts x c) : tiers x c = true ↔ Fused.tiers x = true := by
  obtain ⟨sites,mat⟩ := (receipts_iff x c).mp h
  simp only [tiers,Fused.tiers,cached_eq x c h,Bool.and_eq_true,decide_eq_true_eq,
    fun t => packed_iff x.data.e (book x.data) x.data.tree (x.data.tiers t)
      c.values (c.matrices t) sites (mat t)]

theorem tiersLeft_iff (r : PacketReceipts x d cap ns) (h : Receipts x c) :
    tiers x c = true ↔ tiersLeft x = true := by
  exact (fused_iff x c h).trans (Fused.tiersLeft_iff x r)

theorem tier_at (h : Receipts x c) (ok : tiers x c = true) (t : Bool) :
    Fused.packed x.data.e (book x.data) x.data.tree (x.data.tiers t) = true := by
  exact Fused.tier_at x ((fused_iff x c h).mp ok) t

theorem endpoint (r : PacketReceipts x d cap ns) (h : Receipts x c)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true) (tier : tiers x c = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact ContourParts.endpoint x r pay seed ((tiersLeft_iff x c r h).mp tier)
    keys masks rows copies tags

end Hoist

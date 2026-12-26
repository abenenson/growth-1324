import Growth1324.Upper.Check.Packet.WindowTests

open GlobalCheck Graph.Binding Graph.Binding.Mask StanleyWilf Filter Topology
namespace Sharded

variable (x : Input)

theorem graph_iff :
    (Complete x key 128 ∧ seeds x.data.d x.data.p = true ∧ Complete x mask 96) ↔
    Graph.Binding.Mask.verify x.data.d x.data.p x.data.strict = true := by
  constructor
  · rintro ⟨hk,hs,hm⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(series_iff x key 128).mpr hk,hs⟩,
        (series_iff x mask 96).mpr hm⟩
  intro h
  obtain ⟨hk,hs,hm⟩ := split_checks h
  exact ⟨(series_iff x key 128).mp hk,hs,(series_iff x mask 96).mp hm⟩

/-- This equivalence stops at the compressed checker. -/
theorem compressed_iff :
    Sharded.accept x = true ↔
      ((PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) &&
        ContourBinding.accept (book x.data) x.data.tree) = true ∧
      Graph.Binding.Mask.verify x.data.d x.data.p x.data.strict = true ∧
      Coefficient.check x.data.e x.data.q (payBook x.data) x.data.d x.data.p x.data.u
        (book x.data) x.data.tree x.data.tiers x.data.rows x.policy x.expansion x.transfer = true) := by
  constructor
  · intro h
    obtain ⟨⟨hg,hk,hm⟩,hr,hd,hl⟩ := (accept_iff x).mp h
    obtain ⟨left,ht⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨common,hs⟩ := Bool.and_eq_true_iff.mp left
    exact ⟨common,(graph_iff x).mp ⟨hk,hs,hm⟩,(coefficient_iff x).mp ⟨ht,hr,hd,hl⟩⟩
  rintro ⟨common,graph,coeff⟩
  obtain ⟨hk,hs,hm⟩ := (graph_iff x).mpr graph
  obtain ⟨ht,hr,hd,hl⟩ := (coefficient_iff x).mpr coeff
  exact (accept_iff x).mpr
    ⟨⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨common,hs⟩,ht⟩,hk,hm⟩,hr,hd,hl⟩
/-- Acceptance of the sharded checks implies acceptance of the underlying global packet. -/
theorem implies (ok : Sharded.accept x = true) : GlobalCheck.accept x.data = true := by
  obtain ⟨common,graph,coeff⟩ := (compressed_iff x).mp ok
  have localProof := Coefficient.implies x.data.e x.data.q (payBook x.data) x.data.d
    x.data.p x.data.u (book x.data) x.data.tree x.data.tiers x.data.rows
    x.policy x.expansion x.transfer coeff
  exact Bool.and_eq_true_iff.mpr ⟨common,Bool.and_eq_true_iff.mpr ⟨graph,localProof⟩⟩

theorem endpoint (ok : Sharded.accept x = true) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact GlobalClient.endpoint x.data (implies x ok)

variable (shared : guards x = true)
  (keys : Complete x key 128) (masks : Complete x mask 96)
  (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2)

include shared keys masks rows copies tags

theorem assemble : Sharded.accept x = true := by
  exact (accept_iff x).mpr ⟨⟨shared,keys,masks⟩,rows,copies,tags⟩

theorem globalOfReceipts : GlobalCheck.accept x.data = true := by
  exact implies x (assemble x shared keys masks rows copies tags)
/-- The shared guards and all five receipt families give `Bound 12` and a growth limit at most 11999/1000. -/
theorem fromReceipts :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact GlobalClient.endpoint x.data (globalOfReceipts x shared keys masks rows copies tags)

end Sharded

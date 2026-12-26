import Growth1324.Upper.Check.SiteWalk.WordWindows

/-! The contour supplies the exact population. Its own partition can differ
from the two packed walks. Every other Hoist check is retained. -/
namespace TierWalk
open Sharded GlobalCheck Folded.Order Folded.Order.Arithmetic Assembly
open StanleyWilf Filter Topology

variable (x : Input) (c : Hoist.Cache x) (t : Bool)
  {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem population (r : ContourParts.PacketReceipts x d cc ns) :
    (order x.data.tree).length = d.size := by
  have len := (ContourParts.chain_sound ((ContourParts.packet_iff x).mp r).chain).1.2.2.2.2
  rw [ContourParts.begin_states,Nat.zero_add] at len
  exact len

theorem walk_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap) :
    Chain x t d.size cap 0 (startStack x t) ↔
    let D := x.data.tiers t
    Fused.walkCheck x.data.e D.word D.pack x.data.tree (next8 D.pack)
      (Fused.stateWith x.data.e (book x.data) D (Fused.limit D.pack.a (D.pack.w*7))
        (Fused.highMask D.pack.a (D.pack.w*7))) = true := by
  refine Iff.trans ⟨chain_sound,chain_complete pos⟩ ?_
  rw [empty_iff,startStack,begin_trace,Nat.zero_mul,Nat.sub_zero]
  have len := congrArg List.length
    (trace_order x.data.tree (fun _ => (x.data.tiers t).pack.root) (update x t))
  rw [List.length_map,population x r] at len
  rw [and_iff_right len]
  simp only [trace,List.forall_mem_cons,Fused.walkCheck,Bool.and_eq_true,Fused.walkAll_iff,
    update,test,checkState]

def localChecks {n : ℕ} (e : Contour.Site ≃ Fin n) (B : Book) (D : Tier n)
    (v : Hoist.Features n) (M : Hoist.Matrix D) : Bool :=
  decide (Fused.rootOK D.pack = true ∧ positiveOK D.a D.dual = true ∧
    Fintype.card (Fin D.r) + 8 * Fintype.card (Fin D.k) ≤ 174 ∧
    (∀ k, Hoist.nearest e B D v M k = true) ∧
    (∀ i, placement D.idx D.pack (fun k => D.S k i) (D.rows i) = true) ∧
    Hoist.upwardCore e B D v = true)

def remaining : Bool :=
  let s := x.data
  let b := Hoist.cachedBook x c
  Coefficient.shared b s.tiers x.policy x.expansion &&
    Coefficient.factor b (x.policy true) x.transfer &&
    decide (∀ u : Bool,
      localChecks s.e (book s) (s.tiers u) c.values (c.matrices u) = true ∧
      extraOK s.e s.q (s.tiers u) = true)

structure Receipts (x : Input) (c : Hoist.Cache x) (d : ContourParts.Directory)
    (cap : ℕ) : Prop where
  residual : remaining x c = true
  walks : ∀ t, Chain x t d.size cap 0 (startStack x t)

theorem packed_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap) :
    Hoist.packed x.data.e (book x.data) x.data.tree (x.data.tiers t) c.values
        (c.matrices t) = true ↔
      localChecks x.data.e (book x.data) (x.data.tiers t) c.values (c.matrices t) = true ∧
        Chain x t d.size cap 0 (startStack x t) := by
  rw [walk_iff x t r pos]
  simp only [Hoist.packed,localChecks,decide_eq_true_eq,and_assoc]

theorem hoist_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap) :
    Receipts x c d cap ↔ Hoist.tiers x c = true := by
  refine Iff.trans (b := remaining x c = true ∧
      ∀ t, Chain x t d.size cap 0 (startStack x t))
    ⟨fun h => ⟨h.residual,h.walks⟩,fun h => ⟨h.1,h.2⟩⟩ ?_
  simp only [remaining,Hoist.tiers,Bool.and_eq_true,decide_eq_true_eq,
    fun u => packed_iff x c u r pos]
  constructor
  · rintro ⟨⟨shared,localOK⟩,both⟩
    exact ⟨shared,fun u => ⟨⟨(localOK u).1,both u⟩,(localOK u).2⟩⟩
  rintro ⟨shared,h⟩
  exact ⟨⟨shared,fun u => ⟨(h u).1.1,(h u).2⟩⟩,fun u => (h u).1.2⟩

theorem tiersLeft_iff (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) :
    Receipts x c d cap ↔ ContourParts.tiersLeft x = true := by
  exact (hoist_iff x c r pos).trans (Hoist.tiersLeft_iff x c r h)
/-- Under the stated receipts and checks with positive capacity, the root sequence has a limit at most `11999/1000` and `Bound 12` holds. -/
theorem endpoint (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) (tier : Receipts x c d cap)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact Hoist.endpoint x c r h pay seed ((hoist_iff x c r pos).mp tier)
    keys masks rows copies tags

end TierWalk

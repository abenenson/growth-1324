import Growth1324.Upper.Check.Contours.Tiers.ContourTiers
import Growth1324.Upper.Check.Payments.Rows.TransitionMass

/-! Typed receipt assembly. Each executable leaf can be checked separately. -/
namespace Joint

open Sharded GlobalCheck ContourParts PayShard PayPack StanleyWilf Filter Topology

/-- Preserve all indices even when a particular code reads only part of the packet. -/
structure Paid (x : Input) (C : Columns) (i : Fin 23714) : Prop where
  success : checkAt C x i = true

/-- No second pass for arithmetic room, contour membership or common inputs. -/
structure Shared (x : Input) (C : Columns) (d : Directory) (cap : ℕ) (ns : List ℕ) : Prop where
  source : Checked x C
  base : Complete x foundation (pieces x.data.n)
  codes : ∀ i, Paid x C i
  seeds : Complete x PayShard.starts 6
  path : PacketReceipts x d cap ns
  policies : Coefficient.shared (payBook x.data) x.data.tiers x.policy x.expansion = true
  transfer : Coefficient.factor (payBook x.data) (x.policy true) x.transfer = true
  packed : ∀ t, Fused.packed x.data.e (book x.data) x.data.tree (x.data.tiers t) = true
  extra : ∀ t, Assembly.extraOK x.data.e x.data.q (x.data.tiers t) = true

structure Bundle (x : Input) (C : Columns) (d : Directory) (cap : ℕ) (ns : List ℕ) : Prop where
  shared : Shared x C d cap ns
  keys : Complete x key 128
  masks : Complete x mask 96
  blocks : Complete x block 96
  copies : Complete x dest 96
  labels : Complete x label 2

variable {x : Input} {C : Columns} {d : Directory} {cap : ℕ} {ns : List ℕ}

theorem Shared.payment (h : Shared x C d cap ns) : PayPack.Pass x C :=
  ⟨h.source,h.base,fun i => (h.codes i).success⟩

theorem Shared.tiers (h : Shared x C d cap ns) : Fused.tiers x = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.policies,h.transfer⟩,
    decide_eq_true fun t => ⟨h.packed t,h.extra t⟩⟩

/-- Restore the original four guards by implication, without running them. -/
theorem Shared.guards (h : Shared x C d cap ns) : Sharded.guards x = true := by
  have pay := PayPack.replace h.source h.base (fun i => (h.codes i).success)
  have tier := (tiers_iff x h.path).mpr ((Fused.tiersLeft_iff x h.path).mp h.tiers)
  exact (guardsIff x).mpr ⟨⟨⟨pay,ContourParts.contour x h.path⟩,h.seeds⟩,tier⟩

theorem Bundle.accept (h : Bundle x C d cap ns) : Sharded.accept x = true :=
  assemble x h.shared.guards h.keys h.masks h.blocks h.copies h.labels

theorem Bundle.globalCheck (h : Bundle x C d cap ns) : GlobalCheck.accept x.data = true :=
  Sharded.implies x h.accept

theorem endpoint (h : Bundle x C d cap ns) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  GlobalClient.endpoint x.data h.globalCheck

end Joint

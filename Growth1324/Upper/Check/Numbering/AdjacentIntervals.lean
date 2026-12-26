import Growth1324.Upper.Check.Numbering.JointPacket

/-! Assemble per-code declarations by adjacent intervals, with no executable enumeration. -/
namespace Joint
open Sharded GlobalCheck ContourParts PayPack Topology

variable {x : Input} {C : Columns} {d : Directory} {cap : ℕ} {ns : List ℕ}

def Span (x : Input) (C : Columns) (lo hi : ℕ) : Prop :=
  ∀ i : Fin 23714, lo ≤ i.val → i.val < hi → Paid x C i

theorem singleton {i : Fin 23714} (h : checkAt C x i = true) :
    Span x C i.val (i.val+1) := by
  intro j lo hi
  have eq : j = i := Fin.ext (by omega)
  subst j
  exact ⟨h⟩

theorem adjacent {lo mid hi : ℕ} (a : Span x C lo mid) (b : Span x C mid hi) :
    Span x C lo hi := by
  intro i l r
  exact (lt_or_ge i.val mid).elim (fun u => a i l u) (fun u => b i u r)

theorem whole : Span x C 0 23714 ↔ ∀ i, Paid x C i :=
  ⟨fun h i => h i (Nat.zero_le _) i.isLt,fun h i _ _ => h i⟩

/-- A client with only the original leaf inputs and a typed cursor chain. -/
theorem typed (src : Checked x C)
    (base : ∀ j, j < PayShard.pieces x.data.n → PayShard.foundation x j = true)
    (codes : Span x C 0 23714)
    (seeds : ∀ j, j < 6 → PayShard.starts x j = true)
    (first : header (book x.data) d = true)
    (chain : Batch x d cap 0 (beginTree x.data.tree) ns)
    (policies : Coefficient.shared (payBook x.data) x.data.tiers x.policy x.expansion = true)
    (transfer : Coefficient.factor (payBook x.data) (x.policy true) x.transfer = true)
    (packed : ∀ t, Fused.packed x.data.e (book x.data) x.data.tree (x.data.tiers t) = true)
    (extra : ∀ t, Assembly.extraOK x.data.e x.data.q (x.data.tiers t) = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (blocks : Complete x block 96) (copies : Complete x dest 96) (labels : Complete x label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (𝓝 L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  have shared : Shared x C d cap ns :=
    ⟨src,fun j h => ⟨base j h⟩,whole.mp codes,fun j h => ⟨seeds j h⟩,
      ⟨first,chain⟩,policies,transfer,packed,extra⟩
  exact Joint.endpoint (x := x) (C := C) (d := d) (cap := cap) (ns := ns)
    ⟨shared,keys,masks,blocks,copies,labels⟩

end Joint

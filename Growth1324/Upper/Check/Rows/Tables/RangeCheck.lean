import Growth1324.Upper.Check.Rows.Tables.SharedSource

/-! The packet and the ranks stay fixed. Source evidence can be supplied
independently of the point windows, including across a window boundary. -/
namespace SliceGuard
open BoundaryParts Sharded GlobalCheck Assembly Signed StanleyWilf Filter Topology
open Graph.Binding.Mask

variable {n : ℕ} (D : Tier n) (v : Hoist.Features n) (M : Hoist.Matrix D)

def slotWindow (j : ℕ) : Bool :=
  window (via D (rankSlot D).symm (slot D v M (2^D.w))) j

def onRow (p : Pattern) (i : Fin (n*8)) : Bool :=
  row D v p ((rankRow n).symm i)

def rowWindow (j : ℕ) : Bool :=
  window (onRow D v (pattern D)) j

def sourceWindow (j : ℕ) : Bool := window (words D) j

variable (x : Input) (c : Hoist.Cache x) (t : Bool)

def localTest : (a : Family) → Fin (size x t a) → Bool
  | .slots => onSlots (x.data.tiers t)
      (slot (x.data.tiers t) c.values (c.matrices t) (2^(x.data.tiers t).w))
  | .rows => onRow (x.data.tiers t) c.values (pattern (x.data.tiers t))

def localWindow (a : Family) (j : ℕ) : Bool :=
  match a with
  | .slots => SliceGuard.slotWindow (x.data.tiers t) c.values (c.matrices t) j
  | .rows => SliceGuard.rowWindow (x.data.tiers t) c.values j

theorem window_eq (a : Family) (j : ℕ) :
    localWindow x c t a j = window (localTest x c t a) j := by
  cases a <;> rfl

structure Local (x : Input) (c : Hoist.Cache x) (t : Bool) (a : Family) (j : ℕ) : Prop where
  checked : localWindow x c t a j = true

theorem local_iff {x : Input} {c : Hoist.Cache x} {t : Bool} {a : Family} {j : ℕ} :
    Local x c t a j ↔ start j < size x t a ∧
      ∀ i : Fin (size x t a), i.val / 4096 = j → localTest x c t a i = true := by
  refine Iff.trans (b := localWindow x c t a j = true) ⟨Local.checked,Local.mk⟩ ?_
  rw [window_eq,window_iff]

theorem test_iff (valid : Valid (x.data.tiers t)) (a : Family) (i : Fin (size x t a)) :
    test x c t a i = true ↔ localTest x c t a i = true := by
  cases a with
  | slots =>
    simp only [test,localTest,onSlots,slot_iff,and_iff_right (valid.slots _ _)]
  | rows =>
    simp only [test,localTest,onRows,onRow,SliceGuard.row_iff,and_iff_right (valid.rows _)]

theorem ticket (valid : Valid (x.data.tiers t)) (a : Family) (j : ℕ) :
    Local x c t a j ↔ Ticket x c t a j := by
  rw [local_iff,ticket_iff]
  simp only [test_iff x c t valid]

def Points : Prop := ∀ a j, start j < size x t a → Local x c t a j

theorem recover (both : ∀ a, BoundaryParts.Complete x c t a) : Valid (x.data.tiers t) := by
  constructor
  · exact fun z l => ((slot_iff ..).mp ((slots_iff x c t).mp (both .slots) z l)).1
  exact fun z => ((SliceGuard.row_iff ..).mp ((rows_iff x c t).mp (both .rows) z)).1

theorem all_iff :
    (Valid (x.data.tiers t) ∧ Points x c t) ↔ ∀ a, BoundaryParts.Complete x c t a := by
  constructor
  · exact fun ⟨v,p⟩ a j b => (ticket x c t v a j).mp (p a j b)
  intro both
  have v := recover x c t both
  exact ⟨v,fun a j b => (ticket x c t v a j).mpr (both a j b)⟩

variable {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

structure Receipts (x : Input) (c : Hoist.Cache x) (d : ContourParts.Directory)
    (cap : ℕ) : Prop where
  once : headers x c = true
  sources : ∀ t, Valid (x.data.tiers t)
  points : ∀ t, Points x c t
  walks : ∀ t, TierWalk.Chain x t d.size cap 0 (TierWalk.startStack x t)

theorem predecessor_iff :
    SliceGuard.Receipts x c d cap ↔ BoundaryParts.Receipts x c d cap := by
  constructor
  · exact fun h => ⟨h.once,fun a => (all_iff x c a).mp ⟨h.sources a,h.points a⟩,h.walks⟩
  intro h
  have r (a : Bool) := (all_iff x c a).mpr (h.ranges a)
  exact ⟨h.once,fun a => (r a).1,fun a => (r a).2,h.walks⟩

theorem endpoint (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) (tier : SliceGuard.Receipts x c d cap)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Sharded.Complete x key 128) (masks : Sharded.Complete x mask 96)
    (rows : Sharded.Complete x block 96) (copies : Sharded.Complete x dest 96)
    (tags : Sharded.Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  BoundaryParts.endpoint x c r pos h ((SliceGuard.predecessor_iff x c).mp tier)
    pay seed keys masks rows copies tags

end SliceGuard

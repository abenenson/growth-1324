import Growth1324.Upper.Check.Packet.PacketWindows
import Growth1324.Upper.Check.Packet.PacketFeatures

open GlobalCheck Graph.Binding Graph.Binding.Mask Assembly Coefficient
namespace Sharded

/-- All table indices, tiers, prices and sites belong to the single underlying packet. -/
structure Input where
  data : Packet
  policy : Bool → Policy
  expansion : (t : Bool) → Expansion (data.tiers t)
  transfer : Transfer data.n

variable (x : Input)

def row (c : Fin 392348) :=
  let s := x.data
  let t := s.p.coarse c.val
  decide (s.p.use c.val ≠ 0 → smallBlock (payBook s) s.p s.u c.val x.policy
    (s.tiers t) (s.rows c) (x.expansion t) s.d = true)

def destination (t : Fin 392348) :=
  let s := x.data
  PayCheck.every fun r : Fin 8 =>
    if Used s.p t r ∧ s.p.coarse t = false ∧ s.p.usc t < 256 ∧ (s.p.usc t).testBit r = true
    then compareCopy (x.policy true) x.transfer (s.out t r) (x.transfer.dest t r) (s.u.dest t r)
    else true

def tag (l : Fin 6919) :=
  let s := x.data
  if 0 < l.val ∧ l.val ≤ 6918 ∧ s.p.labc l = true
  then compareCopy (x.policy true) x.transfer (s.label l) (x.transfer.label l) (s.u.label l)
  else true

def key := shardOK (keyOK x.data.d)
def mask := part x.data.d x.data.p x.data.strict
def block := window (row x)
def dest := window (destination x)
def label := window (tag x)

def tierGuards :=
  let s := x.data
  commonOK s.e s.q (payBook s) (book s) s.tree &&
    Coefficient.shared (payBook s) s.tiers x.policy x.expansion &&
    factor (payBook s) (x.policy true) x.transfer &&
    decide (∀ t : Bool, packedOK s.e (book s) s.tree (s.tiers t) = true ∧
      extraOK s.e s.q (s.tiers t) = true)

def guards :=
  let s := x.data
  (PayCheck.check s.e s.q s.d (payBook s) && ContourBinding.accept (book s) s.tree) &&
    seeds s.d s.p && tierGuards x

/-- Only the short lists of shard numbers are enumerated here. -/
def series (k : ℕ) (f : ℕ → Bool) := (List.range k).all f

def accept :=
  guards x && (series 128 (key x) && series 96 (mask x)) &&
    (series 96 (block x) && (series 96 (dest x) && series 2 (label x)))

/-- Keep packet identity even for checks reading a strict subset of the data. -/
structure Receipt (x : Input) (f : Input → ℕ → Bool) (j : ℕ) : Prop where
  success : f x j = true

def Complete (f : Input → ℕ → Bool) (k : ℕ) := ∀ j, j < k → Receipt x f j

theorem series_iff (f : Input → ℕ → Bool) (k : ℕ) :
    series k (f x) = true ↔ Complete x f k := by
  constructor
  · exact fun h j hj => ⟨List.all_eq_true.mp h j (List.mem_range.mpr hj)⟩
  exact fun h => List.all_eq_true.mpr fun j hj => (h j (List.mem_range.mp hj)).success
/-- Sharded acceptance is equivalent to the shared guards and complete key, mask, block, destination and label receipts. -/
theorem accept_iff :
    Sharded.accept x = true ↔
      ((guards x = true ∧ (Complete x key 128 ∧ Complete x mask 96)) ∧
        (Complete x block 96 ∧ (Complete x dest 96 ∧ Complete x label 2))) := by
  simp only [Sharded.accept,Bool.and_eq_true,series_iff]

theorem block_iff :
    Complete x block 96 ↔ smallAll (payBook x.data) x.data.d x.data.p x.data.u
      x.data.tiers x.data.rows x.policy x.expansion = true := by
  exact Iff.trans
    ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩
    (blocks (row x))

theorem copies_iff :
    (Complete x dest 96 ∧ Complete x label 2) ↔
    smallCopies (payBook x.data) (x.policy true) x.transfer x.data.p x.data.u = true := by
  have d : Complete x dest 96 ↔ PayCheck.every (destination x) = true :=
    Iff.trans ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩
      (blocks (destination x))
  have t : Complete x label 2 ↔ PayCheck.every (tag x) = true :=
    Iff.trans ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩
      (labels (tag x))
  exact (and_congr d t).trans Bool.and_eq_true_iff.symm

theorem coefficient_iff :
    (tierGuards x = true ∧ Complete x block 96 ∧ Complete x dest 96 ∧ Complete x label 2) ↔
    Coefficient.check x.data.e x.data.q (payBook x.data) x.data.d x.data.p x.data.u
      (book x.data) x.data.tree x.data.tiers x.data.rows x.policy x.expansion x.transfer = true := by
  rw [block_iff,copies_iff]
  simp only [tierGuards,Coefficient.check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨base,both⟩,all,cp⟩
    exact ⟨⟨⟨base,cp⟩,both⟩,all⟩
  rintro ⟨⟨⟨base,cp⟩,both⟩,all⟩
  exact ⟨⟨base,both⟩,all,cp⟩

end Sharded

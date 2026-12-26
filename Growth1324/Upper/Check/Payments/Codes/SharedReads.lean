import Growth1324.Upper.Check.Payments.Codes.NeighbouringCodes
import Growth1324.Upper.Check.Payments.Codes.CoefficientLists
import Growth1324.Upper.Check.Rows.Decode.RowSide
import Growth1324.Upper.Data.Rows.Blocks.Table
import Growth1324.Upper.Data.Rows.OutputStarts.Table
import Growth1324.Upper.Data.Rows.Outputs.Table
import Growth1324.Upper.Data.Labels.Values.Table
import Growth1324.Upper.Check.Contours.Production.PackedBanks
import Growth1324.Upper.Data.Keys.Bare.Table
import Growth1324.Upper.Data.Payments.Tags.Table
import Growth1324.Upper.Data.Payments.NormBounds.Table

/-! What the payment test of a code reads, taken from the shared tables of the packet.

Nothing is stored here. The row and label vectors come from the record files, the price from the packed
price bank, the tags and the gauge from their trees, and the block of a code from the word of its bare key.
`Growth1324.Upper.Check.Payments.Codes.FromSharedTables` proves that a packet with these tables gives the same test. -/
namespace PayCodes
open PayPack PayCheck

noncomputable section

/-- A file that no code reads. -/
def unread : Decode.File := ⟨0,1,fun _ => 0⟩

/-- The record files that a code reads. -/
def files : Decode.Files where
  edge := Growth1324.Upper.Data.Decode.Edges.file
  gauge := unread
  start := Growth1324.Upper.Data.Decode.OutputStarts.file
  out := Growth1324.Upper.Data.Decode.Outputs.file
  cstart := unread
  copy := unread
  label := Growth1324.Upper.Data.Decode.Labels.file
  labc := unread
  maps := PacketJoin.mapsFile

/-- The block of a bare key. A word that is not stored reads as zero and gives no block. -/
def graph : Graph.Binding.Tables where
  blocks := fun i => P9Leaf.force (J7.one.get 0 19 i) fun w =>
    cond (Nat.beq w 0) none (some (Word22.field w 0))
  rows := fun _ => none

/-- The payment book over given record files. The test of a code reads no feature. -/
def bookOf (F : Decode.Files) : Book 16796 where
  φ := fun _ _ => 0
  out := fun b s => Decode.vec (Decode.outW F b s)
  label := fun l => Decode.vec (Decode.labelW F l)
  h := fun w => Int.ofNat (Nat.sub (WalkTables.prices.nat (PayOrig.place w)) (Nat.pow 2 63))
  tags := fun w => J7.tags.get [] 15 (PayOrig.place w)
  g := fun w => J7.freeGauge.get 0 15 (PayOrig.place w)
  free := PayOrig.free

/-- The payment book of the codes. -/
def book : Book 16796 := bookOf files

/-- The unchanged test, with label words that are combinations of the thin columns by definition. -/
def Passes (i : Fin 23714) : Prop :=
  PayOrig.run PayOrig.columns (PayOrig.columns.lab book) graph book (PayShard.code i) = true

/-- One code with its label words computed. Every production declaration has this form. -/
def Code (keys : PayFold.Keys) (i : ℕ) : Prop :=
  PayFold.chunk PayFold.lists PayOrig.columns graph book keys i 1 = true

instance (keys : PayFold.Keys) (i : ℕ) : Decidable (Code keys i) :=
  inferInstanceAs (Decidable (PayFold.chunk _ _ _ _ _ _ _ = true))

end

theorem wide_pos : 0 ≤ PayOrig.columns.wide := by decide +kernel
theorem thin_pos : 0 ≤ PayOrig.columns.thin := by decide +kernel

/-! ### From codes to intervals -/

/-- All codes from `a` up to `b`, without `b`, pass the unchanged test. -/
def Span (a b : ℕ) : Prop := ∀ i : Fin 23714, a ≤ i.val → i.val < b → Passes i

theorem Span.none (a : ℕ) : Span a a := fun _ lo hi => absurd hi (Nat.not_lt.mpr lo)

theorem Code.passes {keys : PayFold.Keys} {a : ℕ} (h : Code keys a) (i : Fin 23714)
    (e : i.val = a) : Passes i :=
  PayFold.chunk_run (b := book) PayFold.agrees wide_pos thin_pos h i e.ge
    (by rw [e]; exact Nat.lt_succ_self a)

/-- One more code at the lower end. -/
theorem Code.and {keys : PayFold.Keys} {a b : ℕ} (h : Code keys a) (t : Span (a+1) b) :
    Span a b := fun i lo hi =>
  (Nat.eq_or_lt_of_le lo).elim (fun e => h.passes i e.symm) fun l => t i l hi

/-- Two neighbouring intervals. -/
theorem Span.and {a b c : ℕ} (h : Span a b) (t : Span b c) : Span a c := fun i lo hi =>
  (Nat.lt_or_ge i.val b).elim (h i lo) fun l => t i l hi

/-- The block of a bare key in terms of its word. -/
theorem blocks_eq (i : ℕ) : graph.blocks i = cond (Nat.beq (J7.one.get 0 19 i) 0) none
    (some (Word22.field (J7.one.get 0 19 i) 0)) :=
  P9Leaf.force_eq (J7.one.get 0 19 i) fun w => cond (Nat.beq w 0) none (some (Word22.field w 0))

/-- A code whose key word is not stored reads no row. -/
theorem no_row {w : Graph.Word} (ne : w ≠ []) (z : J7.one.get 0 19 (PayOrig.key w) = 0) :
    PayShard.direct graph w = none := by
  have lost : graph.blocks (PayOrig.key w) = none := by
    rw [blocks_eq,z]
    rfl
  have gone : PayShard.direct graph w = PayShard.direct ⟨fun _ => none,fun _ => none⟩ w :=
    PayOrig.direct_eq lost
  rw [gone]
  unfold PayShard.direct Graph.Binding.fetchBlock
  rw [ite_eq_right ne]
  simp

/-- A code that passes has read a row. -/
theorem Passes.row {i : Fin 23714} (ok : Passes i) :
    ∃ a, PayShard.direct graph (PayShard.code i) = some a := by
  cases e : PayShard.direct graph (PayShard.code i) with
  | some a => exact ⟨a,rfl⟩
  | none =>
    exfalso
    by_cases emp : PayShard.code i = []
    · rw [emp] at e
      cases e
    unfold Passes PayOrig.run PayPack.runCode at ok
    rw [ite_eq_right emp] at ok
    simp [e] at ok

/-- **A code that passes has a stored key word.** Presence is part of the test. -/
theorem Passes.word {i : Fin 23714} (ok : Passes i) (ne : PayShard.code i ≠ []) :
    J7.one.get 0 19 (PayOrig.key (PayShard.code i)) ≠ 0 := by
  intro z
  obtain ⟨a,e⟩ := ok.row
  rw [no_row ne z] at e
  cases e

end PayCodes

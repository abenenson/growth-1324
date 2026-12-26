import Growth1324.Upper.Check.Rows.Dense.Windows.DecodedWindows
import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest

/-! Interface to a packed row bank. The decoder, the signed meaning of each
half, and the packing equality are separate obligations. No production words
or fixed packet occur here. -/

namespace BatchZ.Bank
open Graph.Binding Graph.Binding.Mask BlockZ

/-- This is the square rank, not the scaling exponent of the store test. -/
def rank (coarse : Bool) : ℕ := if coarse then 12 else 14

def rankOK (m : Bool → ℕ) : Bool := decide (m true = 12 ∧ m false = 14)

theorem rankOK_iff (m : Bool → ℕ) : rankOK m = true ↔ ∀ t, m t = rank t := by
  rw [rankOK,decide_eq_true_eq]
  exact ⟨fun h t => by cases t; exact h.2; exact h.1,fun h => ⟨h true,h false⟩⟩

variable {z : Sharded.Input} {a : PlanZ z}

/-- The rank guard on the two literals refers to the actual packet sheets. -/
theorem ranks_iff {K : Bool → TierK} (ck : Checked a K) :
    rankOK (fun t => (K t).sq.m) = true ↔ ∀ t, (z.data.tiers t).r = rank t := by
  rw [rankOK_iff]
  refine forall_congr' fun t => ?_
  rw [(constsOK_iff a t (K t)).mp (ck t)]
  rfl

/-- The payload type can contain both local and foreign words. Equality in
the tie includes that whole payload, even when two tests give the same bit. -/
structure Literal (α : Type) where
  address : ℕ
  coarse : Bool
  use : ℕ
  graph : ℕ
  payload : α

abbrev Entries (α : Type) := Addr → Option (Literal α)

structure Decoder (α : Type) where
  read : Addr → Option α
  before : ℕ → Literal α → Bool
  signed : Literal α → Bool
  packed : Literal α → Bool

variable {α : Type} (D : Decoder α) (bank : Entries α)

def fromPlan (p : Plan) (S : KeyPack.Store) (i : Addr) (x : α) : Literal α :=
  ⟨i.val, tier p i, p.use i.val, S.row i.val, x⟩

/-- Absence on both sides is not a tie. -/
def Tie (p : Plan) (S : KeyPack.Store) (i : Addr) : Prop :=
  ∃ x, D.read i = some x ∧ bank i = some (fromPlan p S i x)

/-- Test the two halves on the same present, correctly addressed literal. -/
def check (i : Addr) : Bool :=
  match bank i with
  | none => false
  | some w =>
    decide (w.address = i.val ∧ 0 < w.use ∧ w.use < 256 ∧ w.graph < 2^176) &&
      (D.before (rank w.coarse) w && D.packed w)

variable (v : ReadZ.PlanR a) (S : KeyPack.Store)

/-- The three decoder obligations are local. They refer to the decoded raw words
of this row, not to the success of any batch, run or window. -/
structure Decodes (i : Addr) : Prop where
  first : ∀ x, D.read i = some x →
    D.before (z.data.tiers (tier z.data.p i)).r (fromPlan z.data.p S i x) =
      beforeWord v S (tier z.data.p i) i (load a (tier z.data.p i) i)
  store : ∀ x, D.read i = some x →
    D.signed (fromPlan z.data.p S i x) = storeOne v (tier z.data.p i) i
  packing : ∀ x, D.read i = some x →
    D.packed (fromPlan z.data.p S i x) = D.signed (fromPlan z.data.p S i x)

/-- The existing fine packing lemma may supply the fine branch. A distinct
coarse proof is required, even when the raw storage format is shared. -/
theorem packing_by_tier (w : Literal α) (fine : Literal α → P9Leaf.Row) (l : P9Leaf.Lanes)
    (coarse : w.coarse = true → D.packed w = D.signed w)
    (ok : w.coarse = false → l.ok = true)
    (len : w.coarse = false → ∀ s ∈ (fine w).slots, s.r.length ≤ 48)
    (pack : w.coarse = false → D.packed w = P9Leaf.packed l (fine w))
    (meaning : w.coarse = false → D.signed w = P9Leaf.signed (fine w)) :
    D.packed w = D.signed w := by
  cases h : w.coarse with
  | true => exact coarse h
  | false =>
    rw [pack h,meaning h]
    exact P9Leaf.packed_eq_signed (ok h) (fine w) (len h)

/-- Once the literal is tied, check both singleton halves at its actual tier. -/
theorem check_eq (ranks : ∀ t, (z.data.tiers t).r = rank t) (i : Addr)
    (active : 0 < z.data.p.use i.val ∧ z.data.p.use i.val < 256)
    (fit : S.row i.val < 2^176) (tie : Tie D bank z.data.p S i)
    (dec : Decodes D v S i) :
    check D bank i = singleBatch v S i := by
  obtain ⟨x,read,lit⟩ := tie
  have good : (fromPlan z.data.p S i x).address = i.val ∧
      0 < (fromPlan z.data.p S i x).use ∧ (fromPlan z.data.p S i x).use < 256 ∧
      (fromPlan z.data.p S i x).graph < 2^176 := ⟨rfl,active.1,active.2,fit⟩
  simp only [check,lit,decide_eq_true good,Bool.true_and]
  change (D.before (rank (tier z.data.p i)) (fromPlan z.data.p S i x) &&
    D.packed (fromPlan z.data.p S i x)) = singleBatch v S i
  rw [← ranks,dec.first x read,dec.packing x read,
    dec.store x read,singleBatch,singleton_split]

variable (K : Bool → TierK)

/-- Both directions are local to this span. The inequalities on use are from
the graph row check, and the graph word bound is from the store agreement. -/
theorem window_iff (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true)
    (rk : rankOK (fun t => (K t).sq.m) = true) (sv : Served z S)
    (j : ℕ) (rows : ∀ i ∈ span j, RowAt z i)
    (tie : ∀ i ∈ span j, Tie D bank z.data.p S i)
    (dec : ∀ i ∈ span j, Decodes D v S i) :
    subwindowWord v S K j = true ↔ j < 384 ∧ ∀ i ∈ span j, check D bank i = true := by
  rw [subwindowWord_iff v S K ck ok j (fun i hi => live_of_row (rows i hi))]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  have h := block_specification (rows i hi)
  rw [check_eq D bank v S ((ranks_iff ck).mp rk) i ⟨h.2.1,h.2.2.1⟩ (sv.fit i) (tie i hi) (dec i hi)]

/-- No separate coverage list is trusted. A missing or false final row cannot
be hidden behind the universal quantifier over window numbers. -/
theorem all_windows_iff (ck : Checked a K) (ok : ∀ t, ReadZ.shared a v t = true)
    (rk : rankOK (fun t => (K t).sq.m) = true) (sv : Served z S) (rows : Rows z)
    (tie : ∀ i, Tie D bank z.data.p S i) (dec : ∀ i, Decodes D v S i) :
    (∀ j, j < 384 → subwindowWord v S K j = true) ↔ ∀ i, check D bank i = true := by
  rw [← all_spans (fun i => check D bank i = true)]
  exact forall₂_congr fun j hj =>
    (window_iff D bank v S K ck ok rk sv j (fun i _ => rows i)
      (fun i _ => tie i) (fun i _ => dec i)).trans (and_iff_right hj)

end BatchZ.Bank

namespace Gauge
open BatchZ BatchZ.Bank Graph.Binding

/-- The signed destination. All premises are about the same packet. Both
sheet ranks, both shared checks, and the decoder and tie remain explicit. -/
theorem windows_bank {α : Type} (p : Packet) (K : Bool → TierK) (S : KeyPack.Store)
    (D : Decoder α) (bank : Entries α)
    (can : Canonical (Unified.blocks (packet p)))
    (masks : Sharded.Complete (input p) Sharded.mask 96)
    (sv : Served (input p) S)
    (ck : Checked (Unified.blocks (packet p)) K)
    (ok : ∀ t, ReadZ.shared (Unified.blocks (packet p)) (Unified.reads (packet p)) t = true)
    (coarse : (p.sheets true).r = 12) (fine : (p.sheets false).r = 14)
    (tie : ∀ i, Tie D bank p.p S i)
    (dec : ∀ i, Decodes D (Unified.reads (packet p)) S i)
    (pass : ∀ i, check D bank i = true) : GaugeMask.Windows p K := by
  have rk : rankOK (fun t => (K t).sq.m) = true := by
    apply (ranks_iff ck).mpr
    intro t
    cases t with
    | false => exact fine
    | true => exact coarse
  apply windows_word p K S can masks sv ck
  exact (all_windows_iff D bank _ S K ck ok rk sv (rows_of_masks masks) tie dec).mpr pass

end Gauge

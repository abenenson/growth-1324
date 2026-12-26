import Growth1324.Upper.Check.Production.IntegerTables
import Growth1324.Upper.Check.Production.Raw.PacketOfTables

/-! The packet and the bank agree at every address, by lookup.

`graph_word` holds for all tables: the row word of the key scan is the decoded one, because the
scan word is defined from it. The header pins need `Wide X`. The graph pins need
the records of every row, which the row test gives. -/

namespace PacketJoin
open Assembly Sharded Graph.Binding Graph.Binding.KeyPack Word22
open Folded.Order.Arithmetic (result amount)
open PayTab (Tab)
open Decode (served rowOK)

variable (X : Tables)

/-! ### One graph store -/

theorem row_split (b : ℕ) :
    (joint X).row b = Decode.rowWord X.files b + 2^176 * tag X b := by
  change rowJ X b = _
  rw [rowJ,strict_eq]
  rfl

/-- **The graph word of the scan is the decoded one,** for every row and all tables. -/
theorem graph_word (b : ℕ) : (joint X).store.row b = Decode.rowWord X.files b := by
  change (joint X).row b % 2^176 = _
  rw [row_split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Decode.row_small b)]

theorem tag_split (b : ℕ) : let e := Decode.edge X.files b
    tag X b = Decode.useE e + 256*Decode.uscE e + ((if Decode.tierE e = true then 65536 else 0) +
      131072*P9Leaf.field 32 (X.owner.get 4 b) 0) := by
  intro e
  rw [tag,P9Leaf.force_eq]
  change _ + 256*_ + (cond (Decode.tierE e) 65536 0 + 131072*_) = _
  cases Decode.tierE e <;> rfl

theorem tag_bits (b : ℕ) : tagBits ((joint X).row b) 0 = tag X b % 2^17 := by
  rw [tagBits,row_split,Nat.mul_zero,Nat.add_zero,Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Decode.row_small b),Nat.zero_add]

/-- The three fields of the mask, for a header that passes its test. The owner stays outside of them. -/
theorem tag_fields {b : ℕ} (h : Decode.Header (F := X.files) b) :
    let e := Decode.edge X.files b
    tagBits ((joint X).row b) 0 % 2^8 = Decode.useE e ∧
      (tagBits ((joint X).row b) 0 >>> 8) % 2^8 = Decode.uscE e ∧
      (tagBits ((joint X).row b) 0).testBit 16 = Decode.tierE e := by
  intro e
  have u : Decode.useE e < 256 := h.use.2
  have v : Decode.uscE e < 256 := h.usc
  have s := tag_split X b
  dsimp only at s
  rw [tag_bits,s,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  change (Decode.useE e + 256*Decode.uscE e + ((if Decode.tierE e = true then 65536 else 0) +
    131072*P9Leaf.field 32 (X.owner.get 4 b) 0)) % 2^17 % 2^8 = Decode.useE e ∧
    (Decode.useE e + 256*Decode.uscE e + ((if Decode.tierE e = true then 65536 else 0) +
      131072*P9Leaf.field 32 (X.owner.get 4 b) 0)) % 2^17 / 2^8 % 2^8 = Decode.uscE e ∧
    decide ((Decode.useE e + 256*Decode.uscE e + ((if Decode.tierE e = true then 65536 else 0) +
      131072*P9Leaf.field 32 (X.owner.get 4 b) 0)) % 2^17 / 2^16 % 2 = 1) = Decode.tierE e
  generalize P9Leaf.field 32 (X.owner.get 4 b) 0 = o
  generalize Decode.useE e = a at u ⊢
  generalize Decode.uscE e = c at v ⊢
  cases Decode.tierE e with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨by omega,by omega,decide_eq_false (by omega)⟩
  | true =>
    simp only [ite_true]
    exact ⟨by omega,by omega,decide_eq_true (by omega)⟩

/-- Every row passes `served`, and the file has no rows beyond the graph. -/
structure Stored : Prop where
  size : X.files.edge.n ≤ 392348
  rows : ∀ b, b < 392348 → served X.files b = true

variable {X}

theorem Stored.of_rows (n : X.files.edge.n ≤ 392348)
    (h : ∀ b, b < 392348 → rowOK X.files b = true) : Stored X :=
  ⟨n,fun b hb => Decode.rowOK_served (h b hb)⟩

section
variable (h : Stored X)
include h

theorem linked : Linked (packet X).p (joint X) where
  use := fun b hb => (tag_fields X (Decode.served_header (h.rows b hb))).1.symm
  usc := fun b hb => (tag_fields X (Decode.served_header (h.rows b hb))).2.1.symm
  coarse := fun b hb => (tag_fields X (Decode.served_header (h.rows b hb))).2.2.symm

theorem agree : Agree (packet X).d (bank X).graph where
  blocks := fun _ _ => rfl
  rows := fun b hb => by
    change Decode.rowsD X.files b = rowList ((joint X).store.row b)
    rw [graph_word]
    exact (Decode.word_rows h.size (h.rows b hb)).symm

theorem graph_pins : RawJoin.GraphPins (packet X).d (packet X).p (bank X) :=
  ⟨agree h,linked h,fun _ _ => rfl⟩

/-- **The graph masks follow from the records of the rows.** The mask half of the key scan is
then a second proof of the same fact. -/
theorem masks_row (b : ℕ) (hb : b < 392348) :
    Mask.blockOK (packet X).d (packet X).p false b = true :=
  Decode.served_block h.size (h.rows b hb) (rest X)
end

/-! ### The header rows -/

variable (X)

/-- What the readers of the three product banks assume about their fields. -/
def Wide : Prop := ∀ t, CloseRule.Widths X.φ (X.tier t).close (X.tier t).up

/-- A row of the packet is the codec's row, read at the consumer's number. -/
theorem fetch_row (t : Bool) (z : Signed.Reserve 16796) :
    RowSource.fetch (Gauge.deck ((packet X).sheets t)) z =
      TableCodec.rowOf X.φ (X.tier t).close (X.tier t).direct (X.tier t).up (X.tier t).fold
        (dims t).k (dims t).m (z.1.val+8*z.2.val) :=
  PayTab.get_vec _ _

variable {X}

theorem cols_small (t : Bool) : (dims t).k ≤ 26 := by cases t <;> decide

theorem near_pin (w : Wide X) (t : Bool) (l : Fin (dims t).m) (r : Fin 8) :
    let a := RowSource.fetch (Gauge.deck ((packet X).sheets t)) (r,RawJoin.rim)
    result (RowSource.closeAt a (a.picks.get l)) 60 = (head X t).near l r := by
  intro a
  have e : a = _ := fetch_row X t (r,RawJoin.rim)
  rw [e]
  exact (congrArg (fun s => result s 60) (CloseRule.row_near X.φ (X.tier t).close
    (X.tier t).direct (X.tier t).up (X.tier t).fold (dims t).k (dims t).m RawJoin.rim.val
    r.isLt l)).trans (CloseRule.near_read (w t) (cols_small t) RawJoin.rim.val r.val l.isLt)

theorem up_pin (w : Wide X) (t : Bool) (r : Fin 8) :
    amount 30 (RowSource.budget (RowSource.fetch (Gauge.deck ((packet X).sheets t))
      (r,RawJoin.rim))) = (head X t).up r := by
  have e := fetch_row X t (r,RawJoin.rim)
  refine (congrArg (fun a : RowSource.Row (dims t).m 30 => amount 30 (RowSource.budget a))
    e).trans ?_
  exact (CloseRule.row_up X.φ (X.tier t).close (X.tier t).direct (X.tier t).up (X.tier t).fold
    (dims t).k (dims t).m RawJoin.rim.val r.isLt).trans
    (CloseRule.up_read (w t) RawJoin.rim.val r.val)

/-! ### All pins -/

/-- The graph pins use `Stored` and the header pins use `Wide`. The remaining fields follow from the table definitions. -/
theorem pins (w : Wide X) (h : Stored X) : RawJoin.Pins (packet X) (bank X) where
  core t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => RawJoin.lane_id _,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  basis t := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  head t := ⟨rfl,rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,near_pin w t,up_pin w t⟩
  side t := ⟨rfl,rfl,rfl,rfl,fun i => congrFun Option.map_id _,rfl,rfl,fun _ => rfl,
    fun i j => congrArg ((side X t).constants.C i) (RawJoin.key_id j).symm,rfl,rfl,fun _ => rfl,
    rfl,rfl,fun i j => congrArg ((side X t).words.C i) (RawJoin.wide_id j).symm,rfl⟩
  width _ := rfl
  offset _ := rfl
  features i := by
    change features X (SiteIndex.rank (SiteIndex.unrank i)).val = _
    rw [SiteIndex.rankUnrank]
    rfl
  q _ _ := rfl
  gauge _ _ := rfl
  h _ := rfl
  tree := rfl
  graph := graph_pins h
  strict := rfl
  move := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,
    fun _ => rfl,fun _ _ => rfl⟩
  out _ _ _ _ := rfl
  dest _ _ _ := ⟨rfl,rfl⟩
  label _ _ := ⟨fun _ => rfl,rfl,rfl⟩

/-- Rank 14 fine and 12 coarse, as its own test. -/
theorem rank_ok (X : Tables) : (bank X).rankOK = true :=
  decide_eq_true fun t => by cases t <;> rfl

end PacketJoin

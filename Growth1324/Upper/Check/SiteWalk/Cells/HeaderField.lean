import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Check.SiteWalk.Cells.HeaderChecks

/-! The field `header` of `PacketJoin.Checks`, for both tiers. Its premises are the weight of the
fixed state and the four plan constants of each tier, all tables of `Y`. -/

namespace PacketFields
open Assembly Folded.Order
open PacketJoin (Tables Checks real bank head core dims mapsFile)

/-- The plan constants by tier. `true` is the coarse tier. -/
noncomputable def planOffsets (t : Bool) : ℕ := cond t coarseOffsets fineOffsets
noncomputable def planMask (t : Bool) : ℕ := cond t coarseMask fineMask
noncomputable def planBlank (t : Bool) : ℕ := cond t coarseZero fineZero
noncomputable def planRoot (t : Bool) : ℕ := cond t coarseRoot fineRoot

/-- **What `Y` has to supply for the headers.** -/
structure HeadInputs (Y : Tables) : Prop where
  root_weight : (PacketJoin.q (real Y) ao).val = 448725072
  offsets : ∀ t, (Y.tier t).offsets = planOffsets t
  mask : ∀ t, (Y.tier t).mask = planMask t
  blank : ∀ t, (Y.tier t).blank = planBlank t
  root : ∀ t, (Y.tier t).root = planRoot t

variable {Y : Tables}

/-- The pairs of scale and dual, as entries of the coefficient file. -/
theorem scale_pairs {n a b : ℕ} (tall : n ≤ 256) (ha : a+n ≤ 43196) (hb : b+n ≤ 43196)
    (ok : Word22.each (pairOK (mapRow8 a n) (mapRow8 b n)) n = true) {j : ℕ} (hj : j < n) :
    0 < entry mapsFile (a+j) ∧ 0 < entry mapsFile (b+j) ∧
      2^80 ≤ entry mapsFile (a+j) * entry mapsFile (b+j) := by
  have e := of_decide_eq_true (Word22.each_iff.mp ok j hj)
  rwa [← map_row rfl hj tall ha,← map_row rfl hj tall hb] at e

/-- The test of the packet's head from its checks, for either tier. No dimension occurs as a
number here, so both sides agree term by term. -/
theorem head_true (t : Bool) {h q : ℕ} (hq : (PacketJoin.q (real Y) ao).val = q)
    (size : 8*(dims t).k*(dims t).m ≤ ((real Y).tier t).close.total)
    (one : ((real Y).tier t).close.total ≤ ((real Y).tier t).close.per)
    (tall : (2*(dims t).m+1)*7+(2*(dims t).m+1) ≤ 2^h) (lanes : (dims t).r+8*(dims t).k ≤ 174)
    (words : wordsOK (dims t).m h (Y.tier t).offsets (Y.tier t).mask (Y.tier t).blank
      (Y.tier t).root = true)
    (pairs : ∀ y, 0 < (head (real Y) t).scale y ∧ 0 < (core (real Y) t).dual y ∧
      2^80 ≤ (head (real Y) t).scale y * (core (real Y) t).dual y)
    (near : ∀ l, l < (dims t).m → laneOK (real Y).φ ((real Y).tier t).close (dims t).k (dims t).m
      16787 q (Y.tier t).root l = true)
    (top : topOK (real Y).φ ((real Y).tier t).up (dims t).m 16787 q (Y.tier t).root = true)
    (room : Folded.Order.Arithmetic.squareRoom 192 (dims t).m 90 = true) :
    (head (real Y) t).check (bank (real Y)).book = true :=
  head_ok (φ := (real Y).φ) (M := ((real Y).tier t).close) (c := ((real Y).tier t).up)
    (k := (dims t).k) (m := (dims t).m) (r := (dims t).r) (W := fun _ _ => 0)
    (scale := (head (real Y) t).scale) (dual := (core (real Y) t).dual)
    (B := (bank (real Y)).book) (by cases t <;> rfl) (by cases t <;> rfl) size one tall lanes
    PacketJoin.rim_value hq words pairs near top room

theorem coarse_head (h : HeadInputs Y) :
    (head (real Y) true).check (bank (real Y)).book = true := by
  refine head_true true (h := 11) h.root_weight (by change 8*10*92 ≤ 7360; decide)
    (by change 7360 ≤ 65536; decide) (by decide) (by decide)
    ?_ (fun y => ?_) (fun l hl => ?_) ?_ coarse_room
  · rw [h.offsets true,h.mask true,h.blank true,h.root true]
    exact coarse_words
  · have hy : pos y < 80 := (finProdFinEquiv y).isLt
    have p := scale_pairs (by decide) (by decide) (by decide) coarse_pairs hy
    have e : pos y = y.2.val+10*y.1.val := rfl
    rw [show 41016+pos y = 40056+12*(8*10)+(y.1.val*10+y.2.val) by omega,
      show 41096+pos y = 40056+(12+1)*(8*10)+(y.1.val*10+y.2.val) by omega] at p
    exact p
  · rw [h.root true]
    exact Word22.each_iff.mp coarse_start l hl
  · rw [h.root true]
    exact coarse_top

theorem fine_head (h : HeadInputs Y) :
    (head (real Y) false).check (bank (real Y)).book = true := by
  refine head_true false (h := 12) h.root_weight (by change 8*20*174 ≤ 27840; decide)
    (by change 27840 ≤ 65536; decide) (by decide) (by decide)
    ?_ (fun y => ?_) (fun l hl => ?_) ?_ fine_room
  · rw [h.offsets false,h.mask false,h.blank false,h.root false]
    exact fine_words
  · have hy : pos y < 160 := (finProdFinEquiv y).isLt
    have p := scale_pairs (by decide) (by decide) (by decide) fine_pairs hy
    have e : pos y = y.2.val+20*y.1.val := rfl
    rw [show 37496+pos y = 35256+14*(8*20)+(y.1.val*20+y.2.val) by omega,
      show 37656+pos y = 35256+(14+1)*(8*20)+(y.1.val*20+y.2.val) by omega] at p
    exact p
  · rw [h.root false]
    exact fine_start l hl
  · rw [h.root false]
    exact fine_top

/-- **The field `header` of `Checks (real Y) c`,** both tiers. -/
theorem header (h : HeadInputs Y) : ∀ t, (head (real Y) t).check (bank (real Y)).book = true
  | true => coarse_head h
  | false => fine_head h

/-- The statement is that of the field, word for word. -/
example {c : Bool → ℕ → TierWalk.Cursor} (k : Checks (real Y) c) (h : HeadInputs Y) :
    type_of% k.header := header h

/-- The nineteen zeros of the copy vector need no evaluation and no premise. -/
theorem zeros (Y : Tables) (j : Fin 26) (a : j ≠ 0) (b : j.val < 20) :
    (PacketJoin.copyLayout (real Y)).V j = 0 := PacketJoin.copy_zeros (real Y) j a b

/-- One number of `Y` gives the root weight. -/
theorem weight_of_node (e : PacketJoin.node (real Y) (PacketJoin.rank (real Y) ao) 0 = 448725072) :
    (PacketJoin.q (real Y) ao).val = 448725072 := by
  unfold PacketJoin.q
  rw [dite_eq_left (show PacketJoin.node (real Y) (PacketJoin.rank (real Y) ao) 0 < 805306368 by
    rw [e]; decide)]
  exact e

end PacketFields

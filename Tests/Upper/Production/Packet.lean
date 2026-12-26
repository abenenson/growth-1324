import Growth1324.Upper.Check.Production.RealTables

/-! Wrong inputs and the test or pin that refuses each one.

Real tables with one change: a feature set to zero, a coefficient off by one, a bank with one
entry less. A synthetic tree lacks the last required chunks. For general tables, tests cover a wrong rank, a blank or missing row,
a flipped tier bit, an absent or misplaced walk, a changed header value, other chunk sizes. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace PacketJoin
open Assembly Graph.Binding Graph.Binding.KeyPack Word22
open Folded.Order.Arithmetic (result)
open PayTab (Tab)

/-! ### Real tables with one change -/

/-- The real features with the first one set to zero. -/
noncomputable def holePhi : TableCodec.Bank :=
  ⟨44,190650,436696,0,2,
    .node (.node
        (.leaf (Nat.sub _root_.Tables.phiPart0 (Nat.mod _root_.Tables.phiPart0 (Nat.pow 2 44))))
        (.leaf _root_.Tables.phiPart1))
      (.node (.leaf _root_.Tables.phiPart2) (.leaf 0))⟩

theorem hole_refused : featuresHere holePhi = false := by decide +kernel

/-- The coefficient file with entry 32000 one higher. -/
noncomputable def changedMaps : Decode.File :=
  ⟨43196,1024,fun k =>
    Nat.add (mapsFile.chunk k) (cond (Nat.beq k 31) (Nat.pow 2 16384) 0)⟩

/-- The comparison with the upward bank and the residue both see the change. -/
theorem changed_entry_refused :
    _root_.Tables.fineUp.int 0 = Decode.two 64 (mapsFile.get 8 32000) ∧
      _root_.Tables.fineUp.int 0 ≠ Decode.two 64 (changedMaps.get 8 32000) := by
  constructor <;> decide +kernel

theorem changed_value_refused :
    Decode.join 65536 changedMaps.chunk 43 % (2^521-1) ≠ mapsWhole % (2^521-1) := by
  decide +kernel

theorem short_bank_refused :
    bankHere { _root_.Tables.fineClose with total := 27839 } 27840 = false := by
  decide +kernel

/-- Chunks 32 to 42 are missing. The full tree of the same height passes. -/
theorem missing_chunk_refused :
    fileHere 43196 1024 6 (.node (Tab.fill (fun k => k) 5 0) (.leaf 0)) = false ∧
      fileHere 43196 1024 6 (Tab.fill (fun k => k) 6 0) = true := by
  constructor <;> decide +kernel

/-- An absent price reads as 1, which is positive, and the presence test fails. -/
theorem absent_price_refused :
    (Tab.leaf (5:ℤ)).get 1 15 3 = 1 ∧ Base.here (Tab.leaf (5:ℤ)) 15 3 = false := by
  decide +kernel

/-! ### All tables -/

theorem short_features_refused {φ : TableCodec.Bank} (h : φ.total ≠ 26*16796) :
    featuresHere φ = false := by
  refine Bool.eq_false_iff.mpr fun ok => ?_
  unfold featuresHere at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact h ok.1.2.1

/-- Edge records in chunks of another size, as in a window that cuts its own files. -/
theorem sizes_refused {F : Decode.Files} (h : F.edge.per ≠ 256) :
    ¬ ∃ T : Trees, F = T.files := by
  rintro ⟨T,rfl⟩
  exact h rfl

/-- Rank 14 on the coarse tier. -/
theorem rank_refused (T : RawJoin.Bank) (h : (T.core true).r = 14) : T.rankOK = false :=
  decide_eq_false fun all => absurd (h.symm.trans (all true)) (by decide +kernel)

variable {X : Tables}

theorem short_rows_refused (n : X.files.edge.n ≤ 392347) : ¬ Stored X := fun h =>
  absurd (Decode.served_header (h.rows 392347 (by norm_num))).stored (Nat.not_lt.mpr n)

theorem blank_row_refused {b : ℕ} (hb : b < 392348) (z : Decode.edge X.files b = 0) :
    ¬ Stored X := fun h =>
  Bool.false_ne_true ((Decode.header_missing (F := X.files) (b := b) (Or.inr z)).symm.trans
    (Decode.header_iff.mpr (Decode.served_header (h.rows b hb))))

theorem tier_bit (w : ℕ) : (tagBits w 0).testBit 16 = w.testBit 192 :=
  tag_bit (w := w) (j := 0) (e := 16) (by decide)

theorem flip_bit (w : ℕ) : (tagBits (w ^^^ 2^192) 0).testBit 16 ≠ (tagBits w 0).testBit 16 := by
  rw [tier_bit,tier_bit,Nat.testBit_xor,Nat.testBit_two_pow_self]
  cases w.testBit 192 <;> decide

/-- One stored joint word with the other tier does not fit the packet. -/
theorem flipped_tier_refused (h : Stored X) {J : Joint} {b : ℕ} (hb : b < 392348)
    (e : J.row b = (joint X).row b ^^^ 2^192) : ¬ Linked (packet X).p J := by
  intro k
  have a := (k.coarse b hb).symm.trans ((linked h).coarse b hb)
  rw [e] at a
  exact flip_bit _ a

theorem absent_walk_refused {n : ℕ} {t : Tab (PayWalk.Walk n)} {h : ℕ} {i : Fin n}
    (z : find t h i.val = none) : walkHere t h i = false := by
  refine Bool.eq_false_iff.mpr fun ok => ?_
  unfold walkHere at ok
  rw [z] at ok
  exact absurd ok Bool.false_ne_true

/-- The walk of another state in this place. -/
theorem moved_walk_refused {n : ℕ} {t : Tab (PayWalk.Walk n)} {h : ℕ} {i : Fin n}
    {w : PayWalk.Walk n} (z : find t h i.val = some w) (ne : w.origin ≠ i) :
    walkHere t h i = false := by
  refine Bool.eq_false_iff.mpr fun ok => ?_
  unfold walkHere at ok
  rw [z] at ok
  exact ne (of_decide_eq_true ok)

/-- Another close value at the header row does not satisfy the pin. -/
theorem header_refused (w : Wide X) (t : Bool) (l : Fin (dims t).m) (r : Fin 8) {v : ℤ}
    (ne : v ≠ (head X t).near l r) :
    result (RowSource.closeAt (RowSource.fetch (Gauge.deck ((packet X).sheets t)) (r,RawJoin.rim))
      ((RowSource.fetch (Gauge.deck ((packet X).sheets t)) (r,RawJoin.rim)).picks.get l)) 60 ≠
        v := by
  intro e
  have p := near_pin w t l r
  exact ne (e.symm.trans p)

#print axioms hole_refused
#print axioms changed_entry_refused
#print axioms changed_value_refused
#print axioms short_bank_refused
#print axioms missing_chunk_refused
#print axioms absent_price_refused
#print axioms short_features_refused
#print axioms sizes_refused
#print axioms rank_refused
#print axioms short_rows_refused
#print axioms blank_row_refused
#print axioms flipped_tier_refused
#print axioms absent_walk_refused
#print axioms moved_walk_refused
#print axioms header_refused
end PacketJoin

import Growth1324.Upper.Check.Production.Join.FilesPresent
import Growth1324.Upper.Check.Production.Join.StoredWalks
import Growth1324.Upper.Check.Contours.Production.Windows.WholeTables

/-! Presence of the packet, a statement of its own next to `Checks`.

`present` proves `PacketJoin.Present (real Y)` from three facts that other modules own: the index law
of all rows and its two ends, which come with the row windows, and the stored codes, which come with
the payment codes. -/

namespace RealTables
open PacketJoin (dims real bankHere walkHere)
open PayTab (Tab)

theorem here_fill {α : Type} (f : ℕ → α) (h a : ℕ) {i : ℕ} (hi : i < 2^h) :
    Base.here (Tab.fill f h a) h i = true := by
  induction h generalizing a i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ h ih =>
    rw [Tab.fill,Base.here]
    split
    · next lt => exact ih a lt
    · next le =>
      rw [pow_succ] at hi
      exact ih _ (by omega)

/-- A walk that passes the comparison with the payment bank is stored under its own key. -/
theorem path_here {B : PaySites.Raw} {W : Tab (PayWalk.Walk 16796)} {i : Fin 16796}
    (ok : pathOK B W i.val = true) : walkHere W 15 i = true := by
  unfold pathOK at ok
  unfold PacketJoin.walkHere
  cases e : PacketJoin.find W 15 i.val with
  | none =>
    rw [e] at ok
    exact absurd ok Bool.false_ne_true
  | some w =>
    rw [e] at ok
    change and (Nat.beq w.origin.val i.val) _ = true at ok
    rw [Bool.and_eq_true] at ok
    exact decide_eq_true (Fin.ext (Nat.eq_of_beq_eq_true ok.1))

theorem walks_here (i : Fin 16796) : walkHere Y.walks 15 i = true :=
  path_here (block_sound i.isLt (paths_blocks (i.val/512) (by have := i.isLt; omega)))

theorem states_here (i : ℕ) (hi : i < Y.stateCount) :
    (Base.here Y.stateWord 15 i && decide ((Y.stateNode.get [] 15 i).length = 11)) = true := by
  have lt : i < 2^15 := lt_of_lt_of_le hi (by decide : 23714 ≤ 2^15)
  -- `StateSide` marks both tables irreducible, so they are opened by name.
  have word : Base.here RealPacket.wordTab 15 i = true := by
    unfold RealPacket.wordTab
    exact here_fill RealPacket.wordOf 15 0 lt
  have node : (RealPacket.nodeTab.get [] 15 i).length = 11 := by
    rw [RealPacket.node_get,ite_eq_left lt]
    rfl
  exact Bool.and_eq_true_iff.mpr ⟨word,decide_eq_true node⟩

theorem direct_here : ∀ t, bankHere (Y.tier t).direct ((dims t).m*(8*(dims t).k)) = true := by
  intro t
  cases t <;> decide +kernel

theorem fold_here : ∀ t, bankHere (Y.tier t).fold (16796*8*(2*(dims t).m+1)) = true
  | false => RealPacket.fine_here
  | true => RealPacket.coarse_here

theorem weights_here (t : Bool) (p : ℕ) (hp : p < (dims t).m*(8*(dims t).k)) :
    Base.here (Y.tier t).weights (Nat.log2 ((dims t).m*(8*(dims t).k))+1) p = true :=
  here_fill (PacketFields.weightBank t).int _ 0 (hp.trans Nat.lt_log2_self)

/-- What `Missing` needs from other modules. -/
structure Elsewhere : Prop where
  /-- The index law of each of 392348 rows. -/
  law : ∀ b, b < 392348 → Decode.law (real Y).files b = true
  /-- Both indexes start at zero and end at the number of stored records. -/
  ends : Decode.ends (real Y).files = true
  /-- The three stored entries of each of 23714 codes. -/
  codes : ∀ i, i < 23714 →
    (Base.here Y.price 15 i && (Base.here Y.tags 15 i && Base.here Y.freeGauge 15 i)) = true

theorem missing (o : Elsewhere) : PacketJoin.Missing Y where
  files := present_files
  law := o.law
  ends := o.ends
  walks := walks_here
  codes := o.codes
  states := states_here
  direct := direct_here
  fold := fold_here
  weights := weights_here

/-- **Presence of the real packet.** -/
theorem present (o : Elsewhere) : PacketJoin.Present (real Y) := PacketJoin.real_present (missing o)

end RealTables

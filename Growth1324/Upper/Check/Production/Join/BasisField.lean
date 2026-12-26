import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Check.Basis.WholeTier

/-! The field `packed` of `Checks (real Y) c` from `cells` and `columns`, for every `Y` with the right
sizes of the thin columns.

The rule of `PriceBasis` reads the reserve weights from a bank of its own. `reserve_stored` compares
all 2688 of them with the coefficient file of the packet, so both sides use the same numbers. -/

namespace RealTables
open PacketJoin

/-- Entries 32119 to 34806 of the coefficient file are the reserve weights. -/
theorem reserve_stored : Word22.each (fun n =>
    decide (Decode.two 64 (mapsFile.get Decode.mapBytes (Nat.add 32119 n)) =
      PriceBasis.reserve.int n)) 2688 = true := by decide +kernel

theorem reserve_row {F : Decode.Files} (h : F.maps = mapsFile) (s : Fin 8) (l : Fin 48) :
    Decode.extraZ F s l = TableCodec.embed PriceBasis.reserve (7*(8*l.val+s.val)) := by
  have same (n : ℕ) (hn : n < 2688) :
      Decode.two 64 (Decode.mapU F (32119+n)) = PriceBasis.reserve.int n := by
    have e := of_decide_eq_true (Word22.each_iff.mp reserve_stored n hn)
    unfold Decode.mapU
    rw [h]
    exact e
  have hs := s.isLt
  have hl := l.isLt
  funext j
  have hj := j.isLt
  change Decode.two 64 (Decode.embed F (32119 + 7*(8*l.val+s.val)) j.val) =
    if j.val = 0 then PriceBasis.reserve.int (7*(8*l.val+s.val))
    else if 20 ≤ j.val then PriceBasis.reserve.int (7*(8*l.val+s.val) + (j.val-19)) else 0
  unfold Decode.embed
  by_cases z : j.val = 0
  · rw [ite_eq_left z,z]
    exact same _ (by omega)
  · have b : Nat.beq j.val 0 = false :=
      Bool.eq_false_iff.mpr fun c => z (Nat.eq_of_beq_eq_true c)
    rw [ite_eq_right z,b,Bool.cond_false]
    by_cases c : 20 ≤ j.val
    · have d : Nat.blt j.val 20 = false :=
        Bool.eq_false_iff.mpr fun e => absurd (Nat.blt_eq.mp e) (by omega)
      rw [d,Bool.cond_false,ite_eq_left c,← same _ (by omega)]
      exact congrArg (fun a => Decode.two 64 (Decode.mapU F a)) (Nat.add_assoc _ _ _)
    · rw [(Nat.blt_eq.mpr (by omega) : Nat.blt j.val 20 = true),Bool.cond_true,ite_eq_right c]
      decide +kernel

variable (Y : Tables)

/-- The basis of each sheet of the packet is the rule over the features and the reserve weights. -/
theorem basis_rule (t : Bool) : ((packet (real Y)).sheets t).basis =
    PriceBasis.rule _root_.Tables.phi PriceBasis.reserve 16796 ((packet (real Y)).sheets t).l := by
  have r : Decode.extraZ (real Y).files = fun s l =>
      TableCodec.embed PriceBasis.reserve (7*(8*l.val+s.val)) :=
    funext fun s => funext fun l => reserve_row rfl s l
  cases t
  all_goals
    change (⟨0,40,2^42,2^100,Decode.extraF,Decode.extraZ (real Y).files,
      fun s j i => if j.val/6 = s.val then TableCodec.phi _root_.Tables.phi i.val (20+j.val%6) else 0,
      fun s j i => FreeRound.dot (Decode.extraZ (real Y).files s j)
        fun q => TableCodec.phi _root_.Tables.phi i.val q.val⟩ : BasisZ.Tables 16796 48) = _
    rw [r]
    rfl

/-- The signed features of the cache are the stored ones. -/
theorem signed_phi (X : Tables) (i : Fin 16796) (j : Fin 26) :
    PayTab.signed (input X) (cache X) i j = TableCodec.phi X.φ i.val j.val := by
  have r : PayTab.rowAt (input X) (cache X) i = features X i.val :=
    of_decide_eq_true (raw_row X i)
  unfold PayTab.signed PayTab.value
  rw [r]
  unfold features TableCodec.natRow
  rw [List.getElem?_map,List.getElem?_range j.isLt]
  rfl

variable {Y}

/-- **The field `packed`** for both tiers from `cells`, `columns` and agreement on all thin-column sizes. -/
theorem packed (cells : Cells (real Y))
    (pre : PaySite.pre (input (real Y)) (cache (real Y)) (real Y).columns = true)
    (sizes : ∀ j, ((real Y).columns.phiThin j).2 = PriceBasis.size j) :
    ∀ t, BasisZ.check (basis (real Y) t) (real Y).columns = true := fun t =>
  PriceBasis.packed_real (packet (real Y)) (cache (real Y)) (real Y).columns t (ready cells) pre
    sizes (signed_phi (real Y)) (by cases t <;> rfl) (basis_rule Y t)

/-- One changed weight is refused. -/
theorem reserve_refused : decide (Decode.two 64 (mapsFile.get Decode.mapBytes 32119) =
    PriceBasis.reserve.int 0 + 1) = false := by decide +kernel

end RealTables

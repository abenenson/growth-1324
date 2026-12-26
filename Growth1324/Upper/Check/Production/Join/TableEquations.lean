import Growth1324.Upper.Check.Production.Join.PacketTables
import Growth1324.Upper.Data.Facts.Keys.States.Part000
import Growth1324.Upper.Data.Facts.Keys.States.Part001
import Growth1324.Upper.Check.Production.Join.StoredWalks
import Growth1324.Upper.Check.Contours.Production.Windows.WholeTables
import Growth1324.Upper.Check.SiteWalk.Cells.HeaderField
import Growth1324.Upper.Check.SiteWalk.Cells.CellsField
import Growth1324.Upper.Check.Payments.Sites.FeatureBasis

/-! The equations that the checks of the packet ask for, at the one `Y`.

Those that hold by definition are `rfl`. Two numbers that are stored in two modules are compared as
numbers. -/

namespace RealTables
open PacketJoin (dims real)

/-! ### The form that the walk modules ask for -/

/-- **The packet is `X (whole Y)`.** Neither `fill` nor `whole` changes a table of `Y`. -/
theorem form : real Y = RealPacket.X (RealPacket.whole Y) := by
  have e : (RealPacket.X (RealPacket.whole Y)).tier = (real Y).tier := by
    funext t
    cases t <;> rfl
  change _ = ({ real Y with tier := (RealPacket.X (RealPacket.whole Y)).tier } :
    PacketJoin.Tables)
  rw [e]

/-! ### Cells and headers -/

theorem cell_inputs : PacketFields.CellInputs Y :=
  PacketFields.inputs_of_banks (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)

/-- The fixed state of the headers is state 0 of the packed table. -/
theorem root_rank : RealWalk.real.slot (RealWalk.addr Folded.Order.ao.val) - 1 = 0 := by
  decide +kernel

theorem root_node : RealWalk.qOf (RealWalk.real.node 0) = 448725072 := by decide +kernel

theorem head_inputs : PacketFields.HeadInputs Y where
  root_weight := PacketFields.weight_of_node (by
    have r : PacketJoin.rank (real Y) Folded.Order.ao = 0 :=
      (RealPacket.rank_fill (RealPacket.whole Y) Folded.Order.ao).trans root_rank
    rw [r]
    exact (RealPacket.node_fill (RealPacket.whole Y) (i := 0) (by decide) 0).trans root_node)
  offsets t := by
    cases t <;> decide +kernel
  mask t := by
    cases t <;> decide +kernel
  blank t := by
    cases t <;> decide +kernel
  root t := by
    cases t <;> decide +kernel

/-! ### Labels -/

/-- The label row of the payment basis is chunk 0 of the label file. -/
theorem label_zero : T.label.get 0 7 0 = PayInputs.label0 := by decide +kernel

theorem label_row : Y.files.label.get 208 0 = PaySites.labelRow := PaySites.label_of label_zero

/-! ### Walks -/

/-- Every state is a record of the packed table: the empty one is record 10, and the table is closed
under opens and closes. -/
theorem all_states (s : Contour.State) :
    ∃ i, i < RealWalk.N ∧ RealWalk.read RealWalk.real i = s := by
  obtain ⟨s,h⟩ := s
  induction h with
  | nil =>
    refine ⟨10,by decide,?_⟩
    rw [RealWalk.read,RealWalk.origin.1,RealWalk.origin.2,RealWalk.st_site (by decide)]
    exact congrArg Contour.enter ((SiteIndex.zero _).mp (SiteIndex.rankUnrank _))
  | up h ih =>
    obtain ⟨i,hi,e⟩ := ih
    have a := RealPacket.all_facts i hi
    refine ⟨RealWalk.upOf (RealWalk.real.node i),?_,?_⟩
    · rcases a.parent with p | ⟨_,p⟩
      · exact p.trans hi
      · rw [p]
        decide
    · rw [← a.up,e]
      rfl
  | down h ih =>
    obtain ⟨i,hi,e⟩ := ih
    have a := RealPacket.all_facts i hi
    refine ⟨RealWalk.finOf (RealWalk.real.node i),a.fin,?_⟩
    rw [a.down,e]
    rfl

theorem states_agree {r : ℕ} (hr : r < 23714) :
    RealWalk.qOf (RealWalk.real.node r) =
        P9Leaf.field 64 (PaySites.nodeAt PaySites.bank r) 0 ∧
      PaySites.rankAt PaySites.bank
        (Base.number (Contour.suffix (RealWalk.read RealWalk.real r).val)) = r+1 := by
  refine state_sound (RealPacket.all_facts r hr).site (block_sound hr ?_)
  rcases Nat.lt_or_ge (r/512) 24 with h | h
  · exact states_low _ h
  · exact states_high _ h (by omega)

/-- **The three facts of `Supplied`** for the payment bank and the packet. -/
theorem supplied : Supplied PaySites.bank (real Y) where
  rank s r h := by
    obtain ⟨i,hi,rfl⟩ := all_states s
    have e := (states_agree hi).2
    rw [e] at h
    obtain rfl : i = r := Nat.succ.inj h
    exact RealPacket.own_rank (RealPacket.whole Y) (RealPacket.all_facts i hi).here
  weight r hr := by
    rw [← (states_agree hr).1]
    exact RealPacket.node_fill (RealPacket.whole Y) hr 0
  walk := paths

/-- `PaySites.Loaded` itself is false here. The packet gives the number 0, which no state has, the
rank of the empty state, and the bank stores no rank there. -/
theorem not_loaded : ¬ PaySites.Loaded PaySites.bank (real Y) := by
  intro L
  have a := L.rank 0 (by decide)
  have b : PaySites.rankAt PaySites.bank 0 = 0 := by decide +kernel
  rw [PaySites.rankO,ite_eq_left b] at a
  have c : (real Y).stateRank.get (real Y).stateCount 20 0 = RealPacket.rankOf 0 :=
    (RealPacket.rank_get _ _).trans (ite_eq_left (by decide))
  rw [c] at a
  have d : RealPacket.rankOf 0 = 10 := by decide +kernel
  rw [d] at a
  exact absurd a (by decide)

end RealTables

import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Data.Facts.Sites.CoarseCells
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part000
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part001
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part002
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part003
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part004
import Growth1324.Upper.Data.Facts.Sites.FineCells.Part005

/-! The field `cells` of `PacketJoin.Checks`: all 27840 fine and 7360 coarse cells, in nine windows.
Its premises are two equalities on tables of `Y`, the weights and the direct products. -/

namespace PacketFields
open Assembly
open PacketJoin (Tables Checks Cells real core mat dims mapsFile)
open PayTab (Tab)

/-! ### Lanes -/

theorem coarse_rows (l : ℕ) (h : l < 92) : rowOK coarseRows 10 12 40 7 l = true := by
  rcases Nat.lt_or_ge l 46 with a | a
  · exact Word22.each_iff.mp coarse_lanes0 l a
  have e := Word22.each_iff.mp coarse_lanes1 (l-46) (by omega)
  rwa [Nat.add_sub_cancel' a] at e

theorem fine_part {a n l : ℕ}
    (ok : Word22.each (fun l => rowOK fineRows 20 14 40 8 (a+l)) n = true) (lo : a ≤ l)
    (hi : l < a+n) : rowOK fineRows 20 14 40 8 l = true := by
  have e := Word22.each_iff.mp ok (l-a) (by omega)
  rwa [Nat.add_sub_cancel' lo] at e

theorem fine_pair {a b l : ℕ}
    (x : Word22.each (fun l => rowOK fineRows 20 14 40 8 (a+l)) 15 = true)
    (y : Word22.each (fun l => rowOK fineRows 20 14 40 8 (b+l)) 14 = true) (e : b = a+15)
    (lo : a ≤ l) (hi : l < a+29) : rowOK fineRows 20 14 40 8 l = true := by
  rcases Nat.lt_or_ge l b with h | h
  · exact fine_part x lo (by omega)
  · exact fine_part y h (by omega)

theorem fine_rows (l : ℕ) (h : l < 174) : rowOK fineRows 20 14 40 8 l = true := by
  rcases Nat.lt_or_ge l 29 with a | a
  · exact fine_pair fine_lanes0a fine_lanes0b rfl (Nat.zero_le _) a
  rcases Nat.lt_or_ge l 58 with b | b
  · exact fine_pair fine_lanes1a fine_lanes1b rfl a b
  rcases Nat.lt_or_ge l 87 with c | c
  · exact fine_pair fine_lanes2a fine_lanes2b rfl b c
  rcases Nat.lt_or_ge l 116 with d | d
  · exact fine_pair fine_lanes3a fine_lanes3b rfl c d
  rcases Nat.lt_or_ge l 145 with e | e
  · exact fine_pair fine_lanes4a fine_lanes4b rfl d e
  exact fine_pair fine_lanes5a fine_lanes5b rfl e h

/-! ### The packet reads these rows -/

/-- **What `Y` has to supply for the cells.** Both tables are read at every address. -/
structure CellInputs (Y : Tables) : Prop where
  weights : ∀ t p, p < (dims t).m*(8*(dims t).k) →
    (Y.tier t).weights.get 0 (Nat.log2 ((dims t).m*(8*(dims t).k))+1) p = (weightBank t).int p
  direct : ∀ t p, p < (dims t).m*(8*(dims t).k) →
    (Y.tier t).direct.int p = (directBank t).int p

/-- Lanes are stored in their natural order. -/
theorem lane_no (t : Bool) (l : Fin (dims t).m) : laneNo ((dims t).idx
    (Bool.and_eq_true_iff.mp (Decode.shape_valid t)).2 l) = l.val := by
  have a := (dims t).readLane (Bool.and_eq_true_iff.mp (Decode.shape_valid t)).2 l
  have b : (dims t).atLane l = l.val := by
    change (List.range (dims t).m)[l.val]?.getD _ = l.val
    rw [List.getElem?_range l.isLt]
    rfl
  rw [b] at a
  refine Eq.trans ?_ a
  cases (dims t).idx (Bool.and_eq_true_iff.mp (Decode.shape_valid t)).2 l <;> rfl

theorem coarse_col (y : Col 10) : pos y < 80 := (finProdFinEquiv y).isLt
theorem fine_col (y : Col 20) : pos y < 160 := (finProdFinEquiv y).isLt

/-- The four coefficient tables of the coarse tier, entry by entry. -/
theorem coarse_A (x y : Col 10) : entry mapsFile (25600+(x.1.val*10+x.2.val)*(8*10)+
    (y.1.val*10+y.2.val)) = short (coarseRows.A (pos x)) (pos y) := by
  have hx := coarse_col x
  exact map_row (by rw [pos_eq,pos_eq]; omega) (coarse_col y) (by decide) (by omega)

theorem coarse_H (d : Fin 12) (y : Col 10) : entry mapsFile (40056+d.val*(8*10)+
    (y.1.val*10+y.2.val)) = short (coarseRows.H d.val) (pos y) := by
  have hd := d.isLt
  exact map_row (by rw [pos_eq]; omega) (coarse_col y) (by decide) (by omega)

theorem coarse_Z (d : Fin 12) (y : Col 10) : entry mapsFile (40056+(12+2)*(8*10)+d.val*(8*10)+
    (y.1.val*10+y.2.val)) = short (coarseRows.Z d.val) (pos y) := by
  have hd := d.isLt
  exact map_row (by rw [pos_eq]; omega) (coarse_col y) (by decide) (by omega)

theorem coarse_S (y : Col 10) : entry mapsFile (40056+(12+1)*(8*10)+
    (y.1.val*10+y.2.val)) = short coarseRows.S (pos y) := by
  exact map_row (by rw [pos_eq]; omega) (coarse_col y) (by decide) (by decide)

/-- The four coefficient tables of the fine tier, entry by entry. -/
theorem fine_A (x y : Col 20) : entry mapsFile (0+(x.1.val*20+x.2.val)*(8*20)+
    (y.1.val*20+y.2.val)) = short (fineRows.A (pos x)) (pos y) := by
  have hx := fine_col x
  exact map_row (by rw [pos_eq,pos_eq]; omega) (fine_col y) (by decide) (by omega)

theorem fine_H (d : Fin 14) (y : Col 20) : entry mapsFile (35256+d.val*(8*20)+
    (y.1.val*20+y.2.val)) = short (fineRows.H d.val) (pos y) := by
  have hd := d.isLt
  exact map_row (by rw [pos_eq]; omega) (fine_col y) (by decide) (by omega)

theorem fine_Z (d : Fin 14) (y : Col 20) : entry mapsFile (35256+(14+2)*(8*20)+d.val*(8*20)+
    (y.1.val*20+y.2.val)) = short (fineRows.Z d.val) (pos y) := by
  have hd := d.isLt
  exact map_row (by rw [pos_eq]; omega) (fine_col y) (by decide) (by omega)

theorem fine_S (y : Col 20) : entry mapsFile (35256+(14+1)*(8*20)+
    (y.1.val*20+y.2.val)) = short fineRows.S (pos y) := by
  exact map_row (by rw [pos_eq]; omega) (fine_col y) (by decide) (by decide)

variable {Y : Tables}

theorem coarse_binds (h : CellInputs Y) :
    Binds coarseRows 10 12 40 (core (real Y) true).tier (mat (real Y) true) 92 := by
  have deep : Nat.log2 (92*(8*10))+1 = 13 := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,coarse_A,coarse_H,coarse_Z,coarse_S,lane_no true,
    fun p l q hl hq e => ?_,fun p l q hl hq e => ?_⟩
  · have lt : 80*l+q < 7360 := by omega
    have w := h.weights true p.val (e ▸ lt)
    refine Eq.trans w ?_
    rw [e]
    exact (in_parts (b := coarseWeight) (n := 80) (c := 51) rfl rfl rfl hq lt).symm
  · have lt : 80*l+q < 7360 := by omega
    have w := h.direct true p.val (e ▸ lt)
    change (Tab.fill (fun p => (_root_.Tables.coarseClose.int p,(Y.tier true).direct.int p))
      (Nat.log2 (92*(8*10))+1) 0).get (0,0) (Nat.log2 (92*(8*10))+1) p.val = _
    rw [deep,Tab.read,ite_eq_left (by omega),Nat.zero_add,w,e]
    exact Prod.ext (one_part (b := _root_.Tables.coarseClose) (n := 80) rfl rfl hq lt
        (by decide)).symm
      (one_part (b := coarseDirect) (n := 80) rfl rfl hq lt (by decide)).symm

theorem fine_binds (h : CellInputs Y) :
    Binds fineRows 20 14 40 (core (real Y) false).tier (mat (real Y) false) 174 := by
  have deep : Nat.log2 (174*(8*20))+1 = 15 := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,fine_A,fine_H,fine_Z,fine_S,lane_no false,
    fun p l q hl hq e => ?_,fun p l q hl hq e => ?_⟩
  · have lt : 160*l+q < 27840 := by omega
    have w := h.weights false p.val (e ▸ lt)
    refine Eq.trans w ?_
    rw [e]
    exact (in_parts (b := fineWeight) (n := 160) (c := 25) rfl rfl rfl hq lt).symm
  · have lt : 160*l+q < 27840 := by omega
    have w := h.direct false p.val (e ▸ lt)
    change (Tab.fill (fun p => (_root_.Tables.fineClose.int p,(Y.tier false).direct.int p))
      (Nat.log2 (174*(8*20))+1) 0).get (0,0) (Nat.log2 (174*(8*20))+1) p.val = _
    rw [deep,Tab.read,ite_eq_left (by omega),Nat.zero_add,w,e]
    exact Prod.ext (one_part (b := _root_.Tables.fineClose) (n := 160) rfl rfl hq lt
        (by decide)).symm
      (one_part (b := fineDirect) (n := 160) rfl rfl hq lt (by decide)).symm

/-- **The field `cells` of `Checks (real Y) c`:** all 35200 cells. -/
theorem cells (h : CellInputs Y) : Cells (real Y)
  | true => all_cells (h := 7) (coarse_binds h) (by decide) (by decide) (by decide) coarse_rows
  | false => all_cells (h := 8) (fine_binds h) (by decide) (by decide) (by decide) fine_rows

/-- The statement is that of the field, word for word. -/
example {c : Bool → ℕ → TierWalk.Cursor} (k : Checks (real Y) c) (h : CellInputs Y) :
    type_of% k.cells := cells h

/-- Seven fine windows and two coarse windows, each of size 4096 except the last of each tier, which has 3264 cells. -/
theorem cell_windows (h : CellInputs Y) :
    (∀ j : Fin 7, Sharded.window
      (PayTab.matOK (core (real Y) false).tier (mat (real Y) false)) j.val = true) ∧
    ∀ j : Fin 2, Sharded.window
      (PayTab.matOK (core (real Y) true).tier (mat (real Y) true)) j.val = true := by
  refine ⟨fun j => (cells h false).windows _ ?_,fun j => (cells h true).windows _ ?_⟩
  · change 4096*j.val < 174*(8*20)
    omega
  · change 4096*j.val < 92*(8*10)
    omega

/-- If the weight tables are filled from the weight banks and the direct tables equal the direct banks, Y satisfies CellInputs. -/
theorem inputs_of_banks (a : ∀ t, (Y.tier t).weights = Tab.fill (weightBank t).int
      (Nat.log2 ((dims t).m*(8*(dims t).k))+1) 0)
    (b : ∀ t, (Y.tier t).direct = directBank t) : CellInputs Y := by
  refine ⟨fun t p hp => ?_,fun t p _ => by rw [b]⟩
  have lt : p < 2^(Nat.log2 ((dims t).m*(8*(dims t).k))+1) := hp.trans Nat.lt_log2_self
  rw [a,Tab.read,ite_eq_left lt,Nat.zero_add]

end PacketFields

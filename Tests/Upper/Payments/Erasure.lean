import Growth1324.Upper.Check.Walks.SharedColumns

namespace PayErase
open PayPack GlobalCheck Sharded

def strip (D : Columns) : PayShare.Columns := ⟨D.wide,D.thin,D.phiWide,D.phiThin,D.psi⟩

variable (x : Input) (D : Columns)

def rebuild := (strip D).view (payBook x.data)

theorem checked (h : Checked x D) : Checked x (rebuild x D) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun l _ _ => PayShare.derived _ _ l⟩

theorem live (h : Checked x D) (w : Graph.Word) (l : ℕ) (hl : l ∈ PayShard.expected w) :
    (rebuild x D).lab l = D.lab l := by
  obtain ⟨lo,hi⟩ := expectedLimit h.2.2.2.2.1 hl
  exact (of_decide_eq_true (h.2.2.2.2.2 l lo hi)).symm

theorem row_eq (h : Checked x D) (p : Test) (w : Graph.Word) (v z : FreeRound.Vec) :
    row p (rebuild x D) (payBook x.data) w v z = row p D (payBook x.data) w v z := by
  unfold PayPack.row
  dsimp only
  have same : ∀ l ∈ PayShard.expected w, labelCell (rebuild x D) ((payBook x.data).h w)
      (demand (rebuild x D) v) l = labelCell D ((payBook x.data).h w) (demand D v) l := by
    intro l hl
    unfold labelCell
    rw [live x D h w l hl]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true]
  refine and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => ?_
  rw [same l hl]
  rfl

theorem code_eq (h : Checked x D) (i : Fin 23714) :
    PayShare.code x (strip D) i = checkAt D x i := by
  change checkAt (rebuild x D) x i = _
  simp only [checkAt,runCode,row_eq x D h]

theorem room_eq (h : Checked x D) (i : Fin 23714) :
    PayShare.roomAt x (strip D) i = spaceAt D x i := by
  change spaceAt (rebuild x D) x i = _
  simp only [spaceAt,fitsCode,row_eq x D h]

theorem erase (h : Pass x D) : Pass x (rebuild x D) :=
  ⟨checked x D h.1,h.2.1,fun i => (code_eq x D h.1 i).trans (h.2.2 i)⟩

theorem no_loss (c : Hoist.Cache x) (hc : Hoist.Receipts x c) (W : PayWalk.Table x.data.n) :
    (∃ C, PayShare.Payment x c W C) ↔ ∃ D, PayWalk.Payment x c W D := by
  constructor
  · exact fun ⟨C,a⟩ => ⟨_,(PayShare.bridge x c W C hc).mp a⟩
  rintro ⟨D,a⟩
  obtain ⟨hw,h⟩ := (PayWalk.pass_iff x c W D hc).mp a
  exact ⟨strip D,(PayShare.bridge x c W _ hc).mpr
    ((PayWalk.pass_iff x c W _ hc).mpr ⟨hw,erase x D h⟩)⟩

end PayErase

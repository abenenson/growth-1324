import Growth1324.Upper.Data.Facts.Payments.Walks.Part000
import Growth1324.Upper.Data.Facts.Payments.Walks.Part001
import Growth1324.Upper.Data.Facts.Payments.Walks.Part002
import Growth1324.Upper.Data.Facts.Payments.Walks.Part003
import Growth1324.Upper.Data.Facts.Payments.Walks.Part004
import Growth1324.Upper.Data.Facts.Payments.WalkBases.Part000
import Growth1324.Upper.Data.Facts.Payments.WalkBases.Part001
import Growth1324.Upper.Data.Facts.Payments.WalkBases.Part002
import Growth1324.Upper.Data.Facts.Payments.WalkBases.Part003
import Growth1324.Upper.Data.Facts.Payments.WalkBases.Part004
import Growth1324.Upper.Check.Payments.Sites.WindowsPresent

/-! Two fields of `Checks (real Y) c` and one of `Present (real Y)`, on all 16796 sites.

`Y` is any table packet that shares three tables with the stored bytes (`Loaded bank Y`) and whose
label 1 is the stored one. `supply` and `supply_missing` put the results into the structures of
the packet, so the fields have exactly the statements that the packet asks for. `load bank Y` is a
packet with the first property. -/

namespace PaySites
open PacketJoin

noncomputable section
variable {Y : PacketJoin.Tables}

/-- The real tables keep the walks, the ranks and the records of `Y`. -/
theorem real_loaded (L : Loaded bank Y) : Loaded bank (real Y) := ⟨L.rank,L.node,L.walk⟩

theorem five {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) :
    ∀ j, j < 5 → p j
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | 4, _ => h4
  | n+5, h => absurd h (by omega)

/-- **`Checks.walks` of the real packet.** -/
theorem walks_field (L : Loaded bank Y) :
    ∀ j : Fin 5, Sharded.window (PayTab.walkOK (input (real Y)) (cache (real Y))) j.val = true :=
  fun j => walks_blocks (real_loaded L) (by have := j.isLt; omega)
    (five (p := Blocks (walkBlock bank)) walk0 walk1 walk2 walk3 walk4 j.val j.isLt)

/-- **`Checks.base` of the real packet.** -/
theorem base_field (lab : Y.files.label.get 208 0 = labelRow) :
    ∀ j, j < 5 → PayShard.foundation (input (real Y)) j = true :=
  fun j hj => base_blocks lab (by omega) (five (p := Blocks baseBlock) base0 base1 base2 base3 base4 j hj)

/-- The presence test, window by window. -/
theorem here_field (L : Loaded bank Y) :
    ∀ j, j < 5 → Sharded.window (walkHere Y.walks 15) j = true :=
  fun j hj => here_window L (by omega)
    (five (p := fun j => sweep (upto 16796 (hereOK bank)) 12 (4096*j) = true)
      here0 here1 here2 here3 here4 j hj)

/-- **`Missing.walks` and `Present.walks`:** all 16796 walks are stored under their own keys. -/
theorem here_all (L : Loaded bank Y) : ∀ i, walkHere Y.walks 15 i = true := fun i =>
  ((Sharded.window_iff (n := 16796) _).mp
    (here_field L (i.val/4096) (by have := i.isLt; omega))).2 i rfl

/-! ### In the structures of the packet -/

/-- The exact fields of `Checks (real Y) c`. -/
theorem supply {c : Bool → ℕ → TierWalk.Cursor} (L : Loaded bank Y)
    (lab : Y.files.label.get 208 0 = labelRow) (k : Checks (real Y) c) : Checks (real Y) c :=
  { k with walks := walks_field L, base := base_field lab }

/-- The exact field of `Missing Y`, and through `real_present` the one of `Present (real Y)`. -/
theorem supply_missing (L : Loaded bank Y) (m : Missing Y) : Missing Y := { m with walks := here_all L }

theorem present_walks (L : Loaded bank Y) :
    ∀ i, walkHere (real Y).walks 15 i = true := here_all (real_loaded L)

/-! ### A packet with these tables -/

/-- Use the three byte banks, set `stateCount` to 23714 and take the record files from `T`. Keep the remaining fields of `Y`. -/
def filled (T : Trees) (Y : PacketJoin.Tables) : PacketJoin.Tables :=
  { load bank Y with files := T.files }

theorem filled_loaded (T : Trees) (Y : PacketJoin.Tables) : Loaded bank (filled T Y) :=
  ⟨(loaded bank Y).rank,(loaded bank Y).node,(loaded bank Y).walk⟩

/-- **All three checks for one packet.** The premise is chunk 0 of the label file. -/
theorem filled_checks {T : Trees} (h : T.label.get 0 7 0 = PayInputs.label0)
    (Y : PacketJoin.Tables) :
    (∀ j : Fin 5, Sharded.window (PayTab.walkOK (input (real (filled T Y)))
      (cache (real (filled T Y)))) j.val = true) ∧
    (∀ j, j < 5 → PayShard.foundation (input (real (filled T Y))) j = true) ∧
    ∀ i, walkHere (real (filled T Y)).walks 15 i = true :=
  ⟨walks_field (filled_loaded T Y),base_field (label_of h),present_walks (filled_loaded T Y)⟩

end

end PaySites

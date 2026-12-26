import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.CleanCopies
import Growth1324.Upper.Data.Facts.Rows.CleanLabels
import Growth1324.Upper.Check.Rows.Windows.ShortTestSound

/-! From the windows to the row test of the upper bound.

`rows_of_windows` has one premise, the facts of all 384 windows. The number of rows and the tests of all
copy and label records are supplied here. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Growth1324.Upper.Data.RowWindows

/-- All 74685 copy records are clean. -/
theorem copies_clean : ∀ a, a < packetFiles.copy.n →
    WindowLight.clean 10 (WindowLight.copyVec packetFiles a) = true := fun a h =>
  CleanCopies.records a (Nat.zero_le a) (Nat.lt_of_lt_of_eq h (Nat.zero_add 74685).symm)

/-- All 6918 label records are clean. -/
theorem labels_clean : ∀ a, a < packetFiles.label.n →
    WindowLight.clean 20 (WindowLight.labelVec packetFiles a) = true := fun a h =>
  CleanLabels.records a (Nat.zero_le a) (Nat.lt_of_lt_of_eq h (Nat.zero_add 6918).symm)

/-- The windows from 0 to `n-1`. -/
def FirstWindows (n : Nat) : Prop := ∀ j, j < n → WindowFacts j

/-- No window yet. -/
theorem FirstWindows.nil : FirstWindows 0 := fun j h => absurd h (Nat.not_lt_zero j)

/-- The next window follows without a gap. -/
theorem FirstWindows.add {n : Nat} (h : FirstWindows n) (w : WindowFacts n) : FirstWindows (n+1) :=
  fun j g => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g)).elim (h j) fun e => e ▸ w

/-- A row lies in one of the 384 windows. -/
theorem fact_of_windows (w : FirstWindows 384) {b : Nat} (h : b < 392348) : RowFacts packetFiles b :=
  w (b/1024) (by omega) b h rfl

/-- **The row test of the upper bound from its 384 windows.** The conclusion is the test `Decode.rowOK`
for every row. The facts of all windows are the only premise. -/
theorem rows_of_windows (w : FirstWindows 384) :
    ∀ b, b < 392348 → _root_.Decode.rowOK packetFiles b = true :=
  WindowLight.rows_of_light packet_size (fun _ h => (fact_of_windows w h).served)
    (fun _ h => (fact_of_windows w h).light) (fun _ h => (fact_of_windows w h).second)
    copies_clean labels_clean

/-- **The index law for every row from the 384 windows.** -/
theorem law_of_windows (w : FirstWindows 384) :
    ∀ b, b < 392348 → _root_.Decode.law packetFiles b = true :=
  fun _ h => (fact_of_windows w h).law

end Growth1324.Upper.Check.Rows.Windows

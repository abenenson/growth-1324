import Growth1324.Upper.Check.Payments.Columns.ColumnBlocks
import Growth1324.Upper.Check.Payments.Columns.Gap.GapRows
import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Data.Payments.Columns.AllColumns

/-! Cross-check: feature column 1 at stride 480 by the state by state evaluator, all
16,796 states, with the features of `GapReal.row`. -/
namespace FeatureColumns.Slow
open PayPack PayBlocks

/-- The body of `PayTab.signed` at the rows `GapReal.row`. -/
noncomputable def storedWide : Fin 16796 → FreeRound.Vec := GapRow.signed GapReal.row

def widePlan : Plan :=
  [(1024,537648722936), (1024,549515140469), (1024,537530235352), (1024,536991440983),
   (1024,556410450713), (1024,537086697411), (1024,537452545908), (1024,536870467236),
   (1024,536827514098), (1024,537168767779), (1024,536961778140), (1024,537045956921),
   (1024,536475053024), (1024,536596193869), (1024,536479390898), (1024,536005465854),
   (412,400293870849)]

theorem wideSlow00 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    0 1024 537648722936 = true := by decide +kernel
theorem wideSlow01 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    1024 1024 549515140469 = true := by decide +kernel
theorem wideSlow02 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    2048 1024 537530235352 = true := by decide +kernel
theorem wideSlow03 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    3072 1024 536991440983 = true := by decide +kernel
theorem wideSlow04 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    4096 1024 556410450713 = true := by decide +kernel
theorem wideSlow05 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    5120 1024 537086697411 = true := by decide +kernel
theorem wideSlow06 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    6144 1024 537452545908 = true := by decide +kernel
theorem wideSlow07 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    7168 1024 536870467236 = true := by decide +kernel
theorem wideSlow08 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    8192 1024 536827514098 = true := by decide +kernel
theorem wideSlow09 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    9216 1024 537168767779 = true := by decide +kernel
theorem wideSlow10 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    10240 1024 536961778140 = true := by decide +kernel
theorem wideSlow11 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    11264 1024 537045956921 = true := by decide +kernel
theorem wideSlow12 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    12288 1024 536475053024 = true := by decide +kernel
theorem wideSlow13 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    13312 1024 536596193869 = true := by decide +kernel
theorem wideSlow14 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    14336 1024 536479390898 = true := by decide +kernel
theorem wideSlow15 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    15360 1024 536005465854 = true := by decide +kernel
theorem wideSlow16 : part 480 offset (fun i => extend storedWide i 1) (PayOrig.columns.phiWide 1).1
    16384 412 400293870849 = true := by decide +kernel

theorem wideJoin : joinOK 480 16796 offset (PayOrig.columns.phiWide 1) widePlan = true := by decide +kernel

theorem wideColumn : PayShift.column 480 offset storedWide PayOrig.columns.phiWide 1 = true :=
  column_of_blocks 480 offset _ PayOrig.columns.phiWide 1 widePlan
    ⟨wideSlow00, wideSlow01, wideSlow02, wideSlow03, wideSlow04, wideSlow05, wideSlow06,
   wideSlow07, wideSlow08, wideSlow09, wideSlow10, wideSlow11, wideSlow12, wideSlow13,
   wideSlow14, wideSlow15, wideSlow16, trivial⟩ wideJoin

end FeatureColumns.Slow

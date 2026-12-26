import Growth1324.Upper.Check.Payments.Columns.ColumnBlocks
import Growth1324.Upper.Check.Payments.Columns.Gap.GapRows
import Growth1324.Upper.Data.Payments.Columns.Gap
import Growth1324.Upper.Data.Payments.Columns.AllColumns

/-! Cross-check: feature column 1 at stride 152 by the state by state evaluator, all
16,796 states, with the features of `GapReal.row`. -/
namespace FeatureColumns.Slow
open PayPack PayBlocks

/-- The body of `PayTab.signed` at the rows `GapReal.row`. -/
noncomputable def stored : Fin 16796 → FreeRound.Vec := GapRow.signed GapReal.row

def thinPlan : Plan :=
  [(1024,537648722936), (1024,549515140469), (1024,537530235352), (1024,536991440983),
   (1024,556410450713), (1024,537086697411), (1024,537452545908), (1024,536870467236),
   (1024,536827514098), (1024,537168767779), (1024,536961778140), (1024,537045956921),
   (1024,536475053024), (1024,536596193869), (1024,536479390898), (1024,536005465854),
   (412,400293870849)]

theorem thinSlow00 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    0 1024 537648722936 = true := by decide +kernel
theorem thinSlow01 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    1024 1024 549515140469 = true := by decide +kernel
theorem thinSlow02 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    2048 1024 537530235352 = true := by decide +kernel
theorem thinSlow03 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    3072 1024 536991440983 = true := by decide +kernel
theorem thinSlow04 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    4096 1024 556410450713 = true := by decide +kernel
theorem thinSlow05 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    5120 1024 537086697411 = true := by decide +kernel
theorem thinSlow06 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    6144 1024 537452545908 = true := by decide +kernel
theorem thinSlow07 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    7168 1024 536870467236 = true := by decide +kernel
theorem thinSlow08 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    8192 1024 536827514098 = true := by decide +kernel
theorem thinSlow09 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    9216 1024 537168767779 = true := by decide +kernel
theorem thinSlow10 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    10240 1024 536961778140 = true := by decide +kernel
theorem thinSlow11 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    11264 1024 537045956921 = true := by decide +kernel
theorem thinSlow12 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    12288 1024 536475053024 = true := by decide +kernel
theorem thinSlow13 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    13312 1024 536596193869 = true := by decide +kernel
theorem thinSlow14 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    14336 1024 536479390898 = true := by decide +kernel
theorem thinSlow15 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    15360 1024 536005465854 = true := by decide +kernel
theorem thinSlow16 : part 152 offset (fun i => extend stored i 1) (PayOrig.columns.phiThin 1).1
    16384 412 400293870849 = true := by decide +kernel

theorem thinJoin : joinOK 152 16796 offset (PayOrig.columns.phiThin 1) thinPlan = true := by decide +kernel

theorem thinColumn : PayShift.column 152 offset stored PayOrig.columns.phiThin 1 = true :=
  column_of_blocks 152 offset _ PayOrig.columns.phiThin 1 thinPlan
    ⟨thinSlow00, thinSlow01, thinSlow02, thinSlow03, thinSlow04, thinSlow05, thinSlow06,
   thinSlow07, thinSlow08, thinSlow09, thinSlow10, thinSlow11, thinSlow12, thinSlow13,
   thinSlow14, thinSlow15, thinSlow16, trivial⟩ thinJoin

end FeatureColumns.Slow

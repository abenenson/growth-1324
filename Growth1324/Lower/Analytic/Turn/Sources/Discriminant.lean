module

public import Growth1324.Lower.Analytic.Turn.Grid.SixEntries

/-! # Real discriminant identity and common scalar inputs -/
@[expose] public section
namespace Domino.Motif.Eight.SharedRed
open Station Spatial Filter Topology
set_option maxHeartbeats 500000

/-- Reassociate in the reals before applying any interval operation. -/
theorem discOrder (t : ℝ) :
    disc t = chosen.U t*chosen.U t - 4*((t*t*chosen.x)*chosen.L t) := by
  unfold disc
  ring

/-- Multiplication on outward-rounded cells is not associative. -/
theorem orderControl :
    let t : Compact.Cell 12 := ⟨177079160328,177079160329,true⟩
    let x : Compact.Cell 12 := ⟨726500000000,726500000000,true⟩
    let c : Compact.Cell 12 := Compact.Cell.constant 4000000000000
    let tt := t*t
    tt = ⟨31357029022,31357029023,true⟩ ∧
    c*(tt*x) = ⟨91123526336,91123526344,true⟩ ∧
    c*tt*x = ⟨91123526337,91123526341,true⟩ ∧
    c*(tt*x) ≠ c*tt*x := by
  decide +kernel

abbrev Fine := Compact.Cell 31
def timeBox : Fine := ⟨1770791603280875542797196142767,1770791603280875542797196142768,true⟩

theorem timesCovered : Bound timeBox tlo ∧ Bound timeBox thi := by
  constructor <;> refine ⟨rfl,?_⟩ <;>
    norm_num [Compact.Cell.Holds,Compact.scale,timeBox,tlo,thi,Station.center]

variable {t : ℝ}

theorem common (h : t ∈ Set.Icc tlo thi) : Bound timeBox t := by
  have p := (Compact.Cell.pos 31).le
  exact ⟨rfl,timesCovered.1.mem.1.trans (mul_le_mul_of_nonneg_right h.1 p),
    (mul_le_mul_of_nonneg_right h.2 p).trans timesCovered.2.mem.2⟩

theorem timeDomain (h : Bound timeBox t) : t ∈ times := by
  have b := h.mem.2
  norm_num [Compact.Cell.Holds,timeBox,Compact.scale] at b
  exact ⟨(h.mem.pos (by decide +kernel)).le,by linarith only [b]⟩

def decimal (n : ℤ) : Fine := Compact.Cell.constant (n*10^27)

theorem decimalBound (n : ℤ) : Bound (decimal n) ((n:ℝ)/10000) := by
  refine ⟨rfl,?_⟩
  norm_num [decimal,Compact.Cell.Holds,Compact.Cell.constant,Compact.scale]
  constructor <;> apply le_of_eq <;> ring

def xBox := decimal (7265)

theorem xBound : Bound xBox chosen.x := by
  simpa only [chosen,xBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (7265)

def jBox := decimal (-2104)

theorem jBound : Bound jBox chosen.j := by
  simpa only [chosen,jBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (-2104)

def aBox := decimal (2490)

theorem aBound : Bound aBox chosen.a := by
  simpa only [chosen,aBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (2490)

def eBox := decimal (-1581)

theorem eBound : Bound eBox chosen.e := by
  simpa only [chosen,eBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (-1581)

def hBox := decimal (-794)

theorem hBound : Bound hBox chosen.h := by
  simpa only [chosen,hBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (-794)

def bBox := decimal (-726)

theorem bBound : Bound bBox chosen.b := by
  simpa only [chosen,bBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (-726)

def iBox := decimal (1805)

theorem iBound : Bound iBox chosen.i := by
  simpa only [chosen,iBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (1805)

def oBox := decimal (1063)

theorem oBound : Bound oBox chosen.o := by
  simpa only [chosen,oBox,Int.cast_neg,Int.cast_ofNat] using decimalBound (1063)

def num1 := decimal 10000

theorem const1 : Bound num1 1 := by
  convert decimalBound 10000 using 1 <;> norm_num [num1]

def num2 := decimal 20000

theorem const2 : Bound num2 2 := by
  convert decimalBound 20000 using 1 <;> norm_num [num2]

def num3 := decimal 30000

theorem const3 : Bound num3 3 := by
  convert decimalBound 30000 using 1 <;> norm_num [num3]

def num4 := decimal 40000

theorem const4 : Bound num4 4 := by
  convert decimalBound 40000 using 1 <;> norm_num [num4]

end Domino.Motif.Eight.SharedRed

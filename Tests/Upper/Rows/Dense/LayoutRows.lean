import Tests.Upper.Rows.Dense.Premises
import Tests.Upper.Rows.Dense.Samples

/-! The controls at the scalars of the certificate layout: shift 40, offset 2, no read shift, caps
`2^58`, square scale 319, ranks 12 and 14. The rows are those of `Tests.Upper.Rows.Dense.Samples`
with wider fields. The numbers are made up. No table of the certificate occurs. Coarse first. -/
namespace RowLeaf.Controls
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable section

/-! ### Tables and rows -/

/-- The `G` used in the accepted rows at input scale 40. -/
def scaleL (coarse : Bool) : Int := if coarse then 13 else 14

def valueL (coarse : Bool) (s i : Nat) : Int :=
  value coarse s i + (scaleL coarse - scale coarse) * coefG coarse s i

/-- Ceiling with offset 2, nearest, zero, or ceiling, in units of `2^40`. -/
def outputL (coarse : Bool) (s i : Nat) : Int :=
  if i = 0 then (valueL coarse s i + 3 * two 40 - 1) / two 40
  else if i < cols coarse then (valueL coarse s i + two 39) / two 40
  else if i < 20 then 0 else (valueL coarse s i + two 40 - 1) / two 40

/-- Row `c` of a norm over `2 m` digits of 320 bits. -/
def spreadL (m : Nat) (weight : Nat → Int) (c : Nat) : Int :=
  if c < m then weight c * (two (320*c) + two (320*(2*m-1-c))) else 0

def tables (coarse : Bool) : Tier :=
  { tiers coarse with
    H := spreadL (cond coarse 12 14) fun _ => two 7
    Vx := fun _ j => two (128*j)
    Vb := fun s l => if l < 6 then (7-s : Nat) * two (128*(20+l)) else 0
    A := fun s j => enc 64 (8 * cols coarse) (coef s j)
    c := fun s => enc 64 26 (coefG coarse s)
    R := fun s l => enc 70 26 (coefB coarse s l) }

def rowsL : Rows where
  x := fun i => enc 64 (8 * cols (up i)) (input (up i))
  g := fun i => scaleL (up i)
  b := fun _ => enc 64 48 beta
  row := fun _ => graph
  use := fun _ => 255
  up := up
  out := fun a =>
    if a < 24 then enc 64 26 (read 10 (a % 8))
    else if a < 32 then enc 64 26 (read 20 (a % 8))
    else enc 64 26 (outputL (up (a / 8)) (a % 8))
  copy := fun a => enc 64 26 (read 10 (a % 8))
  label := fun l => enc 64 26 (read 20 (3*(l-1)))
  tag := fun l => enc 64 26 (read 10 (3*(l-1)))
  width := cols

theorem layout_width (t : Bool) : rowsL.width t = cond t 10 20 := by cases t <;> rfl

def coarseL : P9Leaf.Row := rowOf (scaled tables true) rowsL 4
def fineL : P9Leaf.Row := rowOf (scaled tables false) rowsL 5

/-! ### Coarse, rank 12 -/

theorem layout_coarse_first : first (scaled tables true) rowsL 4 = true := by decide +kernel
theorem layout_coarse_leaf : leaf (layoutSize true) (layoutLanes true) coarseL = true := by
  decide +kernel

/-- The norm above the allowance in column 0. Rank 12 refuses, rank 14 accepts. -/
def louderC (m : Nat) : Tier :=
  { scaled tables true with m := m, H := spreadL 12 fun c => if c = 0 then two 11 else 0 }
theorem layout_coarse_rank :
    (normOf (louderC 12) rowsL 4, normOf (louderC 14) rowsL 4) = (false,true) := by
  decide +kernel

theorem layout_coarse_no_copy :
    first (scaled tables true) { rowsL with copy := fun _ => 0 } 4 = false := by decide +kernel
theorem layout_coarse_no_label :
    first (scaled tables true) { rowsL with tag := fun _ => 0 } 4 = false := by decide +kernel

/-- The offset and the shift of the test packet, on the same row. -/
theorem layout_coarse_offset :
    leaf { layoutSize true with off := 5 } (layoutLanes true) coarseL = false := by
  decide +kernel
theorem layout_coarse_shift :
    leaf { layoutSize true with r := 59 } (layoutLanes true) coarseL = false := by
  decide +kernel

/-! ### Fine, rank 14 -/

theorem layout_fine_first : first (scaled tables false) rowsL 5 = true := by decide +kernel
theorem layout_fine_leaf : leaf (layoutSize false) (layoutLanes false) fineL = true := by
  decide +kernel

/-- The norm above the allowance in column 13. Rank 14 refuses, rank 12 accepts. -/
def louderF (m : Nat) : Tier :=
  { scaled tables false with m := m, H := spreadL 14 fun c => if c = 13 then two 15 else 0 }
theorem layout_fine_rank :
    (normOf (louderF 14) rowsL 5, normOf (louderF 12) rowsL 5) = (false,true) := by
  decide +kernel

theorem layout_fine_no_label :
    first (scaled tables false) { rowsL with label := fun _ => 0 } 5 = false := by decide +kernel
theorem layout_fine_offset :
    leaf { layoutSize false with off := 3 } (layoutLanes false) fineL = false := by
  decide +kernel
theorem layout_fine_shift :
    leaf { layoutSize false with r := 59 } (layoutLanes false) fineL = false := by
  decide +kernel
end
end RowLeaf.Controls

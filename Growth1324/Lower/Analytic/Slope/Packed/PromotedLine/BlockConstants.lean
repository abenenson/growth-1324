module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.PromotedBlock
public import Growth1324.Lower.Analytic.Slope.Packed.Line.SiteConstants

/-! # The constants of the promoted blocks at the line

The stored data include top coefficients, an inverse divisor and parent coordinates for unit inputs to the
block frozen along the axis line. The interval cells of `lineF` enclose these parents, value and slope, and a
Boolean per group compares the literals with the cells. Each block has checks `pinPivot`, `colsOk` and `restOk`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual axisLine)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The block in interval arithmetic -/

/-- `t * A` of the empty label for the undepthed block, nothing at a depth. -/
def pinFeed : Option ℕ → Vec (Ser 2 Num)
  | none => lineF.shapes.pure.scale lineF.t
  | some _ => Vec.zero

def pinBlock (k : Option ℕ) : Block (Ser 2 Num) :=
  ⟨lineF.t,(lineF.fullQ lineV).scale lineF.t,pinFeed k,(lineF.last plainC).scale lineF.t⟩

def pinSolve (k : Option ℕ) (S : Vec (Ser 2 Num)) (x : Ser 2 Num) : Vec (Ser 2 Num) := (pinBlock k).solve lineF.K S x

def pinTop (k : Option ℕ) (S : Vec (Ser 2 Num)) : Ser 2 Num := lineF.red.J (pinSolve k S 0)

/-- The parent without its known vector. -/
def pinUp (k : Option ℕ) (S : Vec (Ser 2 Num)) (x : Ser 2 Num) : Vec (Ser 2 Num) :=
  upOf lineF.K lineF.t (pinSolve k S x) (((pinSolve k S x).restore lineF.K.y lineF.t x).cat (lineF.last plainC))

def pinUnit : ℕ → Vec (Ser 2 Num)
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,1⟩

/-- Three pivots of the block. -/
def pinPivot (k : Option ℕ) : Bool :=
  serTest ((pinBlock k).den lineF.K (pinBlock k).R.empty) && (serTest ((pinBlock k).valDen lineF.K) &&
    serTest ((pinBlock k).den lineF.K (pinBlock k).R.val))

/-- The block along the axis line as curves. -/
def blockF (k : Option ℕ) : Block (ℝ → ℝ) :=
  ⟨fun _ ↦ τ,lift fun y ↦ (lineBlock k y).Q,lift fun y ↦ (lineBlock k y).R,lift fun y ↦ (lineBlock k y).Z⟩

section Forms
variable (f : FrameRel (Taylor (n := 2) 2 actual.marker) lineF) (g : lineF.solves serTest lineV = true)
include f g

theorem pinBlock_rel (k : Option ℕ) : BlockRel (rel := Taylor (n := 2) 2 actual.marker) (pinBlock k) (blockF k) := by
  have H := lineGerm.sound
  refine ⟨f.t,H.vscale f.t (line_full f g).1,?_,H.vscale f.t (last_rel lineGerm f plain_sound)⟩
  cases k with
  | none => exact H.vscale f.t f.shapes.pure
  | some d => exact H.vzero

variable {k : Option ℕ} (p : pinPivot k = true)
include p

theorem pinSolve_rel {V : Vec (Ser 2 Num)} {R : ℝ → Six} (hV : VecRel (Taylor (n := 2) 2 actual.marker) V (lift R))
    {x : Ser 2 Num} {X : ℝ → ℝ} (hx : Taylor 2 actual.marker x X) :
    VecRel (Taylor 2 actual.marker) (pinSolve k V x) (lift fun y ↦ (lineBlock k y).solve (R y) (X y)) := by
  simp only [pinPivot,Bool.and_eq_true] at p
  exact Promoted.solveRel lineGerm.sound f.K (pinBlock_rel f g k) (lineGerm.test p.1) (lineGerm.test p.2.1)
    (lineGerm.test p.2.2) hV hx

theorem pinTop_rel {V : Vec (Ser 2 Num)} {R : ℝ → Six} (hV : VecRel (Taylor (n := 2) 2 actual.marker) V (lift R)) :
    Taylor 2 actual.marker (pinTop k V) fun y ↦ topL k (R y) y :=
  lineGerm.sound.jRel f.red (pinSolve_rel f g p hV lineGerm.sound.zero)

theorem pinUp_line {V : Vec (Ser 2 Num)} {R : ℝ → Six} (hV : VecRel (Taylor (n := 2) 2 actual.marker) V (lift R))
    {x : Ser 2 Num} {X : ℝ → ℝ} (hx : Taylor 2 actual.marker x X) :
    VecRel (Taylor 2 actual.marker) (pinUp k V x) (lift fun y ↦ upL k (R y) (X y) y) := by
  have H := lineGerm.sound
  have W := pinSolve_rel f g p hV hx
  exact H.upRel f.K f.t W (H.vcat (H.vrestore f.K.y f.t hx W) (last_rel lineGerm f plain_sound))

theorem pinDiv_rel : Taylor 2 actual.marker ((pinBlock k).divisor lineF.K lineF.red) (divL k) := by
  have q := p
  simp only [pinPivot,Bool.and_eq_true] at p
  exact Promoted.divisorRel lineGerm.sound f.K (pinBlock_rel f g k) f.red (lineGerm.test p.1) (lineGerm.test p.2.1)
    (lineGerm.test p.2.2)
end Forms

theorem pinUnit_rel (i : ℕ) : VecRel (Taylor (n := 2) 2 actual.marker) (pinUnit i) (lift fun _ ↦ unitS i) := by
  have o := lineGerm.sound.one
  have z := lineGerm.sound.zero
  match i with
  | 0 => exact ⟨o,z,z,z,z,z⟩
  | 1 => exact ⟨z,o,z,z,z,z⟩
  | 2 => exact ⟨z,z,o,z,z,z⟩
  | 3 => exact ⟨z,z,z,o,z,z⟩
  | 4 => exact ⟨z,z,z,z,o,z⟩
  | _+5 => exact ⟨z,z,z,z,z,o⟩

/-! ## 2. The Boolean -/

def cov (S : Ser 2 Num) (p : Pk) : Bool := covers 2 2 S.co p

/-- The six columns that belong to the source, one solution of the interval system for each. -/
def colsOk (k : Option ℕ) (b : Blk) : Bool :=
  (cov (pinTop k (pinUnit 0)) b.top.empty && (cov (pinUp k (pinUnit 0) 0).empty b.a00 &&
    (cov (pinUp k (pinUnit 0) 0).single b.a10 && (cov (pinUp k (pinUnit 0) 0).l b.a30 &&
      (cov (pinUp k (pinUnit 0) 0).tree b.a40 && cov (pinUp k (pinUnit 0) 0).ll b.a50))))) &&
  ((cov (pinTop k (pinUnit 1)) b.top.single && (cov (pinUp k (pinUnit 1) 0).single b.a11 &&
    cov (pinUp k (pinUnit 1) 0).ll b.a51)) &&
  ((cov (pinTop k (pinUnit 2)) b.top.val && cov (pinUp k (pinUnit 2) 0).val b.a22) &&
  ((cov (pinTop k (pinUnit 3)) b.top.l && (cov (pinUp k (pinUnit 3) 0).l b.a33 &&
    (cov (pinUp k (pinUnit 3) 0).tree b.a43 && cov (pinUp k (pinUnit 3) 0).ll b.a53))) &&
  ((cov (pinTop k (pinUnit 4)) b.top.tree && cov (pinUp k (pinUnit 4) 0).tree b.a44) &&
  (cov (pinTop k (pinUnit 5)) b.top.ll && cov (pinUp k (pinUnit 5) 0).ll b.a55)))))

/-- The column of the value, and the inverse of the divisor itself. -/
def restOk (k : Option ℕ) (b : Blk) : Bool :=
  (cov (pinUp k Vec.zero 1).val b.v2 && (cov (pinUp k Vec.zero 1).l b.v3 &&
    (cov (pinUp k Vec.zero 1).tree b.v4 && cov (pinUp k Vec.zero 1).ll b.v5))) &&
  (safeB (((pinBlock k).divisor lineF.K lineF.red).co 0) &&
    cov ((1 : Ser 2 Num)/(pinBlock k).divisor lineF.K lineF.red) b.inv)

/-- Given `PackLaws` and `lineSafe`, the three block checks imply `LineBlk`. -/
theorem lineBlk_of (P : PackLaws) (safe : lineSafe = true) {k : Option ℕ} {b : Blk} (p : pinPivot k = true)
    (g : colsOk k b = true) (r : restOk k b = true) : LineBlk k b := by
  simp only [lineSafe,Bool.and_eq_true] at safe
  have f := line_frame safe.1
  have s := safe.2.1
  have H := lineGerm.sound
  have U (i : ℕ) := pinUp_line f s p (pinUnit_rel i) (x := 0) (X := fun _ ↦ 0) H.zero
  have V := pinUp_line f s p (V := Vec.zero) (R := fun _ ↦ zeroSix) H.vzero (x := 1) (X := fun _ ↦ 1) H.one
  have T (i : ℕ) := pinTop_rel f s p (pinUnit_rel i)
  have c {a : Ser 2 Num} {q : Pk} {h : ℝ → ℝ} (r : Taylor 2 actual.marker a h) (e : cov a q = true) :
      Rel 2 2 actual.marker q h := P.covers_sound le_rfl r e
  simp only [colsOk,Bool.and_eq_true] at g
  simp only [restOk,Bool.and_eq_true] at r
  obtain ⟨⟨t₀,a₀,a₁,a₃,a₄,a₅⟩,⟨t₁,b₁,b₅⟩,⟨t₂,c₂⟩,⟨t₃,d₃,d₄,d₅⟩,⟨t₄,e₄⟩,t₅,f₅⟩ := g
  obtain ⟨⟨v₂,v₃,v₄,v₅⟩,z,i⟩ := r
  have q := (H.div (safeB_iff.mp z) H.one (pinDiv_rel f s p)).congr (g := fun y ↦ (divL k y)⁻¹)
    (.of_eq (funext fun y ↦ one_div (divL k y)))
  exact {
    top := ⟨c (T 0) t₀,c (T 1) t₁,c (T 2) t₂,c (T 3) t₃,c (T 4) t₄,c (T 5) t₅⟩
    a00 := c (U 0).empty a₀
    a10 := c (U 0).single a₁
    a11 := c (U 1).single b₁
    a22 := c (U 2).val c₂
    a30 := c (U 0).l a₃
    a33 := c (U 3).l d₃
    a40 := c (U 0).tree a₄
    a43 := c (U 3).tree d₄
    a44 := c (U 4).tree e₄
    a50 := c (U 0).ll a₅
    a51 := c (U 1).ll b₅
    a53 := c (U 3).ll d₅
    a55 := c (U 5).ll f₅
    v2 := c V.val v₂
    v3 := c V.l v₃
    v4 := c V.tree v₄
    v5 := c V.ll v₅
    inv := c q i }

end
end Domino.Motif.Eight.Arith.Pack

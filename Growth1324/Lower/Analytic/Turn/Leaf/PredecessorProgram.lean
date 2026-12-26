module

public import Growth1324.Lower.Analytic.Turn.Leaf.StraightLineProgram
public import Growth1324.Lower.Analytic.Turn.Leaf.LeafBounds

/-! # A fixed spatial program for the four predecessor functions -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

inductive Input where
  | weight | free | plain | marked | b0 | c0 | a1 | b1 | c1

variable {p : ℕ} {x : Point}

noncomputable def source : Input → Pilot.Fn
  | .weight => fun _ ↦ chosen.a
  | .free => Y
  | .plain => fun y ↦ pureValue (S y) (T y)
  | .marked => fun y ↦ Short.redCut (S y) (T y)
  | .b0 => fun y ↦ Short.b0 (T y)
  | .c0 => fun y ↦ Short.c0 (T y)
  | .a1 => fun y ↦ Short.a1 (T y)
  | .b1 => fun y ↦ Short.b1 (T y)
  | .c1 => fun y ↦ Short.c1 (T y)

def inputs (r : Site p) (R W : J p) (b : Factors p) : Input → J p
  | .weight => wtJ p 2490
  | .free => r.free
  | .plain => R
  | .marked => W
  | .b0 => flat b.b0
  | .c0 => flat b.c0
  | .a1 => flat b.a1
  | .b1 => flat b.b1
  | .c1 => flat b.c1

theorem inputSound {r : Site p} {g R W : J p} {b : Factors p}
    (hr : Fits r x) (hc : CutFacts x g R W) (hb : FactorFacts x b) :
    ∀ i, Spatial.Tracks x (inputs r R W b i) (source i) := by
  intro i
  cases i with
  | weight => exact aTracks hr.digits
  | free => exact Spatial.free hr.z
  | plain => exact hc.pure
  | marked => exact hc.marked
  | b0 => exact hb.b0.lift
  | c0 => exact hb.c0.lift
  | a1 => exact hb.a1.lift
  | b1 => exact hb.b1.lift
  | c1 => exact hb.c1.lift

def affine (a b : Input) : Term Input := .add (.src a) (.mul (.src b) (.src .free))

def increment : Term Input :=
  .mul (.add (affine .b0 .b1) (affine .c0 .c1)) (.src .plain)

def firstRow : Term Input :=
  .add (.mul (.add (affine .weight .a1) (.mul (affine .b0 .b1) (.src .plain))) (.src .plain))
    (.mul (affine .c0 .c1) (.src .marked))

/-- Execute from the tail. The pair uses last, skipping the newer tree row. -/
def program : List (Term Input) :=
  [.add (.prev 1) increment,
   .add (.prev 0) (.mul (affine .c0 .c1) (.src .plain)),
   .add (.prev 0) increment,
   firstRow]

def table (v : LeafTop.Prior p) : List (J p) := [v.pair, v.tree, v.last, v.value]

theorem realRows : meanings source program =
    [LeafTop.atCuts Short.pair, LeafTop.atCuts Short.tree,
     LeafTop.atCuts Short.last, LeafTop.atCuts Short.value] := by
  rfl

theorem priorSound {env : Input → J p} {v : LeafTop.Prior p}
    (leaves : ∀ i, Spatial.Tracks x (env i) (source i))
    (ok : accepts env program (table v) = true) : LeafTop.PriorFacts x v := by
  have h := sound leaves ok
  rw [realRows] at h
  unfold table at h
  exact ⟨h.get (i := 3) (by simp) (by simp), h.get (i := 2) (by simp) (by simp),
    h.get (i := 1) (by simp) (by simp), h.get (i := 0) (by simp) (by simp)⟩

end Domino.Motif.Eight.JetExpr

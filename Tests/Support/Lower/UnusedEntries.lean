module

public import Growth1324.Lower.Analytic.Slope.Turn.AnchorInterval
public import Growth1324.Lower.Analytic.Labels.Slices.ThreeMarkers

/-! # The promoted anchors at a depth are not read by the slope test

`Site.anchor` has slots `(k, c, u)`. For near depths and labels in the set, `SiteRel` requires cells. No formula of the
slope test reads `(some d, true, u)`: an outer anchor of a promoted row enters through `betaV` only.

* Section 1: two tables that agree outside these slots give the same states, sources, promoted rows,
  fixed line and blocks. This holds for every arithmetic.
* Section 2: these slots filled with the one interval of `anchorBound`. `AnchorCells` then follows from
  its other rows.

Tests that inspect these slots need separate justification. At the three slices `AnchorCells` asks for
containment at the relevant promoted slots, including those filled by `boxTable`. -/
@[expose] public section

/-! ## 1. Independence of the slots -/

namespace Domino.Motif.Eight.Arith
open Forest Checker.Direct.Cuts

/-- Equal outside the promoted slots at a depth. -/
structure SameRead {α : Type} (a b : Option ℕ → Bool → Forest → α) : Prop where
  plain : ∀ k u, a k false u = b k false u
  common : ∀ u, a none true u = b none true u

variable {α : Type} [Ops α]

/-- The same site with another anchor table. -/
def reanchor (z : Site α) (a : Option ℕ → Bool → Forest → α) : Site α := {z with anchor := a}

variable (z : Site α) {a b : Option ℕ → Bool → Forest → α} (h : SameRead a b)
include h

theorem joinStep_same (k : Option ℕ) (u : Forest) (W E : Vec α) :
    joinStep (reanchor z a) k u W E = joinStep (reanchor z b) k u W E := by
  change (⟨reroot z.K.y z.t z.red (a k false u) W,W,upOf z.K z.t W E⟩ : Trip α) =
    ⟨reroot z.K.y z.t z.red (b k false u) W,W,upOf z.K z.t W E⟩
  rw [h.plain k u]

theorem depth_same (d : ℕ) : depth (reanchor z a) d = depth (reanchor z b) d := by
  induction d with
  | zero => exact joinStep_same z h (some 0) .nil _ _
  | succ d ih =>
    rw [depth,ih,depth]
    exact joinStep_same z h (some (d+1)) .nil _ _

theorem states_same (u : Forest) (k : Option ℕ) :
    states (reanchor z a) u k = states (reanchor z b) u k := by
  induction u generalizing k with
  | nil =>
    cases k with
    | none => rfl
    | some d => exact depth_same z h d
  | node c f ic ia =>
    rw [states,ia k,ic none,states]
    exact joinStep_same z h k (.node c f) _ _

theorem known_same (k : Option ℕ) (f c : Forest) :
    known (reanchor z a) k f c = known (reanchor z b) k f c := by
  simp only [known,states_same z h]
  rfl

theorem source_same (k : Option ℕ) (f c : Forest) (get : Forest → Vec α) :
    source (reanchor z a) k f c get = source (reanchor z b) k f c get := by
  simp only [source,states_same z h,known_same z h]
  cases k <;> rfl

theorem promU_same (n : ℕ) (u : Forest) :
    promU (reanchor z a) n u = promU (reanchor z b) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    cases u with
    | nil => rfl
    | node c f =>
      have e : (reanchor z a).anchor none true (.node c f) =
        (reanchor z b).anchor none true (.node c f) := h.common _
      rw [promU,promU,funext ih,source_same z h,known_same z h,e]
      rfl

/-- One promoted row at any outer anchor `r`, as used by the zero-anchor rows of `lineOf`. -/
theorem rowAt_same (r : α) (d : ℕ) (u : Forest) :
    rowAt (reanchor z a) r d u = rowAt (reanchor z b) r d u := by
  cases u with
  | nil => rfl
  | node c f =>
    rw [rowAt,rowAt,funext (promU_same z h _),source_same z h,known_same z h]
    rfl

omit h in
/-- The fixed line reads no anchor at all. -/
theorem gammaOf_same (a b : Option ℕ → Bool → Forest → α) :
    gammaOf (reanchor z a) = gammaOf (reanchor z b) := rfl

omit h in
/-- No block reads an anchor, so no guard does. -/
theorem blockOf_same (a b : Option ℕ → Bool → Forest → α) (k : Option ℕ) :
    blockOf (reanchor z a) k = blockOf (reanchor z b) k := by
  cases k <;> rfl

end Domino.Motif.Eight.Arith

/-! ## 2. The slots filled with one interval -/

namespace Domino.Motif.Eight.Arith.Det
open Forest Spatial Set
open Trajectory (actual anchorBox anchorBound)
noncomputable section

/-- `a`, with `[0, cutRead actual.point 0]` in the promoted slots at a depth. -/
def boxTable (a : AnchorTable) : AnchorTable
  | some _,true,_ => ⟨anchorBox⟩
  | k,c,u => a k c u

theorem boxTable_deep (a : AnchorTable) (d : ℕ) (u : Forest) :
    boxTable a (some d) true u = ⟨anchorBox⟩ := rfl

theorem boxTable_same (a : AnchorTable) : SameRead (boxTable a) a where
  plain k u := by cases k <;> rfl
  common _ := rfl

/-- `AnchorCells` from the unpromoted rows and the undepthed promoted rows. The five promoted rows at a
depth are no premise, and no label is excluded. -/
theorem boxCells {N : Finset Forest} {a : AnchorTable}
    (plain : ∀ k, Near k → ∀ u ∈ N, Holds (a k false u) (anchored k false u actual.point.2.1))
    (common : ∀ u ∈ N, Holds (a none true u) (anchored none true u actual.point.2.1)) :
    AnchorCells N (boxTable a) := by
  intro k n c u hu
  cases c with
  | false =>
    rw [(boxTable_same a).plain k u]
    exact plain k n u hu
  | true =>
    cases k with
    | none => exact common u hu
    | some d => exact anchorBound d u

end
end Domino.Motif.Eight.Arith.Det

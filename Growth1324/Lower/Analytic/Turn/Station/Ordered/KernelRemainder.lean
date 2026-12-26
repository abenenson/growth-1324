module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.SignedElimination

/-! # The ordered kernel remainder from scalar sources and pivot signs -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Last-tree corrections. -/
def Z (x : Point) := lastSix (S x) (T x)
/-- Complete child corrections. -/
def C (x : Point) := wholeSix (S x) (T x)
/-- Empty red component. -/
def U0 (x : Point) := u (T x)
/-- Empty blue component. -/
def Q (x : Point) := q0 (T x) (U0 x) (Z x) (C x)
/-- Empty correction. -/
def B (x : Point) := (Z x).empty

/-- Only these signs are used by the two positive eliminations. -/
structure Guards : Prop where
  e : ∀ x ∈ rect, 0 < simpleDen (T x) (U0 x)
  v : ∀ x ∈ rect, 0 < simpleDen (T x) (Y x)
  a : ∀ x ∈ rect, 0 < 1-T x*Q x
  de : ∀ x ∈ rect, 0 < coupledDen (T x) (U0 x) (Q x) (B x)
  dv : ∀ x ∈ rect, 0 < coupledDen (T x) (Y x) (Q x) (B x)

/-- Restore the actual safety predicate at every point. -/
theorem Guards.safe (p : Guards) {x : Point} (hx : x ∈ rect) : safeAt x.1 x.2.1 x.2.2 := by
  exact ⟨(p.e x hx).ne',(p.v x hx).ne',(p.de x hx).ne',(p.dv x hx).ne'⟩

/-- The four entries without a unit term. -/
structure SignedEntry (i : Six → ℝ) : Prop where
  last : Good (fun x ↦ -i (Z x))
  sum : Good (fun x ↦ blend (T x) (i (Z x)) (i (C x)))

/-- Data needed before solving. -/
structure Sources : Prop where
  red : Good U0
  c0 : Good (fun x ↦ (C x).empty)
  cv : Good (fun x ↦ (C x).val)
  b0 : Good (fun x ↦ chosen.x + blend (T x) (B x) (C x).empty)
  bv : Good (fun x ↦ chosen.x + blend (T x) (Z x).val (C x).val)
  single : SignedEntry Six.single
  leaf : SignedEntry Six.l
  tree : SignedEntry Six.tree
  two : SignedEntry Six.ll

theorem row_plain (h : Ratios Y Q B) {i : Six → ℝ} (w : SignedEntry i)
    {r : Point → ℝ} (hr : Good r) :
    Good (fun x ↦ solveA (T x) (Y x) (Q x) (B x) (r x)
      (T x*(Y x*i (Z x)+i (C x)))) := by
  have j := h.rowGood (z := fun x ↦ i (Z x)) (c := fun x ↦ i (C x))
    value_ord hr (ordered_const (c := 0) le_rfl) w.last w.sum
  simpa only [zero_add] using j

/-- The last row needs both the singleton and its signed combination. -/
theorem Sources.states (p : Sources) (d : Guards) :
    Good (fun x ↦ aL (T x) (U0 x) (Y x) (Z x) (C x)) ∧
    Good (fun x ↦ aTree (T x) (U0 x) (Y x) (Z x) (C x)) ∧
    Good (fun x ↦ aTwo (T x) (U0 x) (Y x) (Z x) (C x)) := by
  have t := size_ord (n := 2)
  have j := simple_good (z := B) p.red p.c0 p.b0 d.e
  have e := ratios (q := Q) (b := B) p.red j.2 j.1 d.e d.a d.de
  have v := ratios (q := Q) (b := B) value_ord j.2 j.1 d.v d.a d.dv
  let l := fun x ↦ aL (T x) (U0 x) (Y x) (Z x) (C x)
  let q := fun x ↦ q1 (T x) (U0 x) (Z x) (C x)
  have hl : Good l := row_plain v p.leaf (t.mul value_ord)
  have n : Good (fun x ↦ chosen.x*q x + (Z x).single) :=
    e.singleGood (z := fun x ↦ (Z x).single) (c := fun x ↦ (C x).single)
      p.red j.1 p.single.last p.single.sum
  have hq : Good q := by
    apply ((n.add p.single.last).mul (ordered_const (inv_pos.mpr x_pos).le)).transfer
    intro x _
    filter_upwards with y
    rw [add_neg_cancel_right,mul_comm chosen.x,mul_inv_cancel_right₀ x_pos.ne']
  have y := ordered_const (n := 2) (show 0 ≤ chosen.y by norm_num [Weights.y,chosen])
  refine ⟨hl,row_plain v p.tree ((t.mul y).mul hl),?_⟩
  exact v.rowGood (z := fun x ↦ (Z x).ll) (c := fun x ↦ (C x).ll)
    value_ord (((t.mul hl).mul hq).add (t.mul hl)) (hl.mul n) p.two.last p.two.sum
/-- The source bounds and positive pivots give `Ordered 2` for the kernel remainder. -/
theorem Sources.ordered (p : Sources) (d : Guards) : Good remainder := by
  have t := size_ord (n := 2)
  have s := marker_ord (n := 2)
  have l := (ordered_const (n := 2) (show 0 ≤ chosen.a by norm_num [chosen])).add
    (s.mul (ordered_const (show 0 ≤ chosen.m by norm_num [m,y,chosen])))
  have tr : Good (fun x ↦ chosen.treeExtra (S x)) := by
    apply ((ordered_const (show 0 ≤ chosen.i by norm_num [chosen])).add
      (s.mul (ordered_const (show 0 ≤ chosen.i+chosen.h*chosen.c/chosen.x by
        norm_num [Weights.c,chosen])))).transfer
    intro x _
    filter_upwards with z
    unfold treeExtra
    ring
  have tw : Good (fun x ↦ chosen.twoExtra (S x)) := by
    apply ((ordered_const (show 0 ≤ chosen.o by norm_num [chosen])).add
      (s.mul (ordered_const (show 0 ≤ chosen.o+chosen.b*chosen.d/chosen.x by
        norm_num [Weights.d,chosen])))).transfer
    intro x _
    filter_upwards with z
    unfold twoExtra
    ring
  have f := simple_good (z := fun x ↦ (Z x).val) value_ord p.cv p.bv d.v
  obtain ⟨a,b,c⟩ := p.states d
  exact ((((t.mul value_ord).mul f.2).add ((t.mul l).mul a)).add
    ((t.mul tr).mul b)).add ((t.mul tw).mul c)

end
end Domino.Motif.Eight.Station

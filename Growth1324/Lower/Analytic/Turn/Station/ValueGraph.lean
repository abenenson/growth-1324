module

public import Growth1324.Lower.Analytic.Turn.Station.SizeDerivative

/-! # The unique continuous vertical zero over the closed base -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- Compact range gives relative continuity even at boundary solutions. -/
theorem compact_root {E : Type} [TopologicalSpace E] {D : Set E} {l r : ℝ}
    {f : E → ℝ → ℝ} (c : ContinuousOn (Function.uncurry f) (D ×ˢ Icc l r))
    (root : ∀ x ∈ D, ∃ y ∈ Icc l r, f x y = 0)
    (uniq : ∀ x ∈ D, ∀ y ∈ Icc l r, ∀ z ∈ Icc l r, f x y = 0 → f x z = 0 → y=z) :
    ∃ g : E → ℝ, ContinuousOn g D ∧ ∀ x ∈ D, g x ∈ Icc l r ∧ f x (g x) = 0 := by
  classical
  choose g hg using fun x : D ↦ (show ∃ y : Icc l r, f x y = 0 from by
    obtain ⟨y,hy,e⟩ := root x x.property
    exact ⟨⟨y,hy⟩,e⟩)
  have co : Continuous g := by
    apply continuous_of_isClosed_graph
    have e : g.graph = {p : D × Icc l r | f p.1 p.2 = 0} := by
      ext p
      change (g p.1 = p.2) ↔ f p.1 p.2 = 0
      exact ⟨fun h ↦ by rw [← h]; exact hg p.1,
        fun h ↦ Subtype.ext (uniq _ p.1.property _ (g p.1).property _ p.2.property (hg p.1) h)⟩
    rw [e]
    have m : Continuous (fun p : D × Icc l r ↦ f p.1 p.2) :=
      c.comp_continuous (f := fun p : D × Icc l r ↦ (p.1.val,p.2.val))
        (by fun_prop) (fun p ↦ ⟨p.1.property,p.2.property⟩)
    exact isClosed_eq m continuous_const
  let G (x : E) := if h : x ∈ D then (g ⟨x,h⟩).val else 0
  refine ⟨G,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · have e : D.domRestrict G = fun x ↦ (g x).val := by
      funext u
      exact dite_eq_left u.property
    rw [e]
    exact continuous_subtype_val.comp co
  intro x hx
  unfold G
  rw [dite_eq_left hx]
  exact ⟨(g ⟨x,hx⟩).property,hg ⟨x,hx⟩⟩

/-- Projection of the closed box. -/
def base : Set (ℝ × ℝ) := Icc (0,0) (finish,thi)
/-- Insert the value coordinate. -/
def pt (p : ℝ × ℝ) (z : ℝ) : Point := (p.1,p.2,z)

theorem mem_domain {p : ℝ × ℝ} {z : ℝ} (a : p ∈ base) (b : z ∈ Icc 1 zhi) :
    pt p z ∈ domain := by
  exact ⟨⟨a.1.1,a.1.2,b.1⟩,a.2.1,a.2.2,b.2⟩

theorem G_mono {x y : Point} (hx : x ∈ domain) (hy : y ∈ domain) (le : x ≤ y)
    (same : x.2.2 = y.2.2) : G x ≤ G y := by
  have e := ordered_remainder.up.2.base.mono (domain_rect hx) (domain_rect hy) le
  unfold upG Y at e
  rw [same] at e
  exact le_of_add_le_add_right e

theorem G_down (h : PathChecks8) {p : ℝ × ℝ} (hp : p ∈ base) :
    StrictAntiOn (fun z ↦ G (pt p z)) (Icc 1 zhi) := by
  have d (z : ℝ) (hz : z ∈ Icc 1 zhi) :
      HasDerivAt (fun y ↦ G (pt p y)) (part false G (pt p z)) z := by
    have j := (ordered_remainder.station (domain_rect (mem_domain hp hz))).2.1
    have e : HasDerivAt (pt p) (0,0,1) z :=
      (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id' z))
    exact j.differentiableAt.hasFDerivAt.comp_hasDerivAt z e
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun z hz ↦ (d z hz).continuousAt.continuousWithinAt)
  intro z hz
  have l := interior_subset hz
  rw [(d z l).deriv]
  exact (Gz_neg h (mem_domain hp l)).trans (by norm_num)

/-- A graph over marker and time. -/
structure Graph (g : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn g base
  val : ∀ p ∈ base, g p ∈ Icc 1 zhi
  eqn : ∀ p ∈ base, G (pt p (g p)) = 0
  mono : MonotoneOn g base
/-- Under `PathChecks8`, a continuous monotone graph over `base` solves `G = 0` with values in `[1, zhi]`. -/
theorem zeroGraph8 (h : PathChecks8) : ∃ g, Graph g := by
  obtain ⟨_,_,_,_,_,_,_,_,j,k,_⟩ := geometry
  have l := (j.trans k).le
  have c : ContinuousOn (Function.uncurry (fun p z ↦ G (pt p z))) (base ×ˢ Icc 1 zhi) := by
    intro x hx
    have a := (ordered_remainder.station (domain_rect (mem_domain hx.1 hx.2))).2.1
    exact (a.continuousAt.comp_of_eq
      (show ContinuousAt (fun y : (ℝ × ℝ) × ℝ ↦ pt y.1 y.2) x by unfold pt; fun_prop)
      rfl).continuousWithinAt
  have root (p : ℝ × ℝ) (hp : p ∈ base) : ∃ z ∈ Icc 1 zhi, G (pt p z) = 0 := by
    have bot := mem_domain hp (left_mem_Icc.mpr l)
    have top := mem_domain hp (right_mem_Icc.mpr l)
    have low := G_mono (left_mem_Icc.mpr (bot.1.trans bot.2)) bot bot.1 rfl
    have hi := G_mono top (right_mem_Icc.mpr (top.1.trans top.2)) top.2 rfl
    have e : G (0,0,1) = 0 := by simp [G,secondEq,kernel8_axis]
    rw [e] at low
    have ct : ContinuousOn (fun z ↦ G (pt p z)) (Icc 1 zhi) :=
      c.comp (f := fun z : ℝ ↦ (p,z)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ hz ↦ ⟨hp,hz⟩)
    exact intermediate_value_Icc' l ct (show (0:ℝ) ∈ Icc (G (pt p zhi)) (G (pt p 1)) from
      ⟨hi.trans h.high.le,low⟩)
  obtain ⟨g,co,a⟩ := compact_root (f := fun p z ↦ G (pt p z)) c root
    (fun p hp _ hy _ hz e f ↦ (G_down h hp).injOn hy hz (e.trans f.symm))
  refine ⟨g,co,fun p hp ↦ (a p hp).1,fun p hp ↦ (a p hp).2,?_⟩
  intro p hp q hq le
  by_contra! bad
  have b := (a p hp).1
  have w := G_mono (mem_domain hp b) (mem_domain hq b) ⟨le.1,le.2,le_rfl⟩ rfl
  have r := (G_down h hq) (a q hq).1 b bad
  exact (w.trans_lt r).ne ((a p hp).2.trans (a q hq).2.symm)

end
end Domino.Motif.Eight.Station

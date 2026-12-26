module

public import Growth1324.Lower.Analytic.Labels.Equations.TriangularSolution

/-! # Marker analyticity of all six coordinates of an actual sum -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {x s w r : ℝ} {T Y : ℝ → ℝ} {G : Obs} {N : Forest → Forest → ℕ}

theorem strip_power (a u : Forest) : Power r (fun z ↦ chosen.strip z a u) := by
  induction u with
  | nil => exact Power.const le_rfl
  | node c u _ ih =>
    have h : 0 ≤ iso a (node c u) := by unfold iso; split <;> norm_num
    exact (Power.const h).add (((Power.const zero_le_one).add
      ((Power.const (slope c).le).mul Power.identity)).mul ih)

theorem Regular.raw_analytic (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (hs : s ∈ Ioo 0 x)
    (hn : N ≤ allCount) (hg : LinearWeight G) {M : ℝ → Obs}
    (hp : ∀ p, Power (x+1) (fun y ↦ M y p))
    (hm : ∀ y, 0 ≤ y → y ≤ x → ∀ p, |M y p| ≤ chosen.marker x p) :
    AnalyticAt ℝ (fun y ↦ total N G (T x) (M y)) s := by
  have e := (h.raw_sum hx hn hg (hm x hx.1.le le_rfl)).summable.norm
  have k : Summable (fun p : Pair ↦ |raw N (T x) p * G p.1| * M x p.2) := by
    apply e.of_norm_bounded
    intro p
    simp only [weighed,Real.norm_eq_abs,abs_mul,abs_abs,le_refl]
  have a := analytic_weighted_sum (F := fun p : Pair ↦ fun y ↦ M y p.2)
    (g := fun p ↦ raw N (T x) p * G p.1) (fun _ ↦ hp _)
    (show x < x+1 by linarith) k ((abs_of_pos hs.1).trans_lt hs.2)
  apply a.congr
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (h.raw_sum hx hn hg (hm y hy.1.le hy.2.le)).tsum_eq

structure AnalyticSix (s : ℝ) (A : ℝ → Six) : Prop where
  empty : AnalyticAt ℝ (fun y ↦ (A y).empty) s
  single : AnalyticAt ℝ (fun y ↦ (A y).single) s
  val : AnalyticAt ℝ (fun y ↦ (A y).val) s
  l : AnalyticAt ℝ (fun y ↦ (A y).l) s
  tree : AnalyticAt ℝ (fun y ↦ (A y).tree) s
  ll : AnalyticAt ℝ (fun y ↦ (A y).ll) s

theorem Regular.analytic_six (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (hs : s ∈ Ioo 0 x)
    (hn : N ≤ allCount) (hg : LinearWeight G) :
    AnalyticSix s (fun y ↦ six N G y (T x)) := by
  have u (a : Forest) := h.raw_analytic hx hs hn hg (M := fun y ↦ chosen.strip y a)
    (strip_power a) (fun _ l r ↦ small_strip l r a)
  exact ⟨analyticAt_const,analyticAt_const,h.raw_analytic hx hs hn hg (M := chosen.marker)
    (marker_power Power.identity) (fun _ l r ↦ small_marker l r),u leaf,u twig,u two⟩

variable {A B : ℝ → Six}

theorem AnalyticSix.scale (h : AnalyticSix s A) (c : ℝ) :
    AnalyticSix s (fun y ↦ (A y).scale c) := by
  exact ⟨analyticAt_const.mul h.empty,analyticAt_const.mul h.single,analyticAt_const.mul h.val,
    analyticAt_const.mul h.l,analyticAt_const.mul h.tree,analyticAt_const.mul h.ll⟩

theorem AnalyticSix.plus (h : AnalyticSix s A) (k : AnalyticSix s B) :
    AnalyticSix s (fun y ↦ (A y).plus (B y)) := by
  exact ⟨h.empty.add k.empty,h.single.add k.single,h.val.add k.val,h.l.add k.l,
    h.tree.add k.tree,h.ll.add k.ll⟩

theorem AnalyticSix.congr (h : AnalyticSix s A) (e : A =ᶠ[𝓝 s] B) :
    AnalyticSix s B := by
  exact ⟨h.empty.congr (e.fun_comp Six.empty),h.single.congr (e.fun_comp Six.single),
    h.val.congr (e.fun_comp Six.val),h.l.congr (e.fun_comp Six.l),
    h.tree.congr (e.fun_comp Six.tree),h.ll.congr (e.fun_comp Six.ll)⟩

theorem Regular.analytic_shapes (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) :
    AnalyticSix s (fun y ↦ pureSix y (T x)) ∧ AnalyticSix s (fun y ↦ lastSix y (T x)) := by
  have j : ∀ᶠ y in 𝓝 s, six allCount (iso nil) y (T x) = pureSix y (T x) ∧
      six blueCount (iso leaf) y (T x) = leafSix y (T x) ∧
      six blueCount (iso twig) y (T x) = twigSix y (T x) ∧
      six blueCount (iso two) y (T x) = twoSix y (T x) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    obtain ⟨a,b,_,c,d⟩ := h.small_shapes hx hy.1 hy.2.le (hy.2.le.trans sm) hi
    exact ⟨a,b,c,d⟩
  have a := (h.analytic_six hx hs le_rfl (weight_iso nil)).congr
    (B := fun y ↦ pureSix y (T x)) (j.mono fun _ e ↦ e.1)
  have b := (h.analytic_six hx hs blue_sub (weight_iso leaf)).congr
    (B := fun y ↦ leafSix y (T x)) (j.mono fun _ e ↦ e.2.1)
  have c := (h.analytic_six hx hs blue_sub (weight_iso twig)).congr
    (B := fun y ↦ twigSix y (T x)) (j.mono fun _ e ↦ e.2.2.1)
  have d := (h.analytic_six hx hs blue_sub (weight_iso two)).congr
    (B := fun y ↦ twoSix y (T x)) (j.mono fun _ e ↦ e.2.2.2)
  have n : AnalyticSix s (fun _ ↦ unitSix) := by constructor <;> exact analyticAt_const
  exact ⟨a,(((n.scale chosen.j).plus (b.scale (chosen.e*chosen.y))).plus
    (c.scale (chosen.h*chosen.c))).plus (d.scale (chosen.b*chosen.d))⟩

end
end Domino.Motif.Eight

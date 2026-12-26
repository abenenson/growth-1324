module

public import Growth1324.Lower.Analytic.Endpoint.EndpointSites

/-! # Simple-site derivative recursion directly at the turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {T Y : ℝ → ℝ} {s w D : ℝ} {G : Obs} {N : Forest → Forest → ℕ}

theorem Turn.end_analytic (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (hn : N ≤ allCount) (hg : ∀ a, |G a| ≤ cutCount a)
    {M : ℝ → Obs} (hp : ∀ a, Power (w+1) (fun y ↦ M y a))
    (hm : ∀ y, 0 ≤ y → y ≤ w → ∀ a, |M y a| ≤ chosen.marker w a) :
    AnalyticAt ℝ (fun y ↦ total N G (T w) (M y)) s := by
  have e := (h.endpoint_raw o hn hg (hm w h.pos.le le_rfl)).norm
  have k : Summable (fun p : Pair ↦ |raw N (T w) p * G p.1| * M w p.2) := by
    apply e.of_norm_bounded
    intro p
    simp only [weighed,Real.norm_eq_abs,abs_mul,abs_abs,le_refl]
  have a := analytic_weighted_sum (F := fun p : Pair ↦ fun y ↦ M y p.2)
    (g := fun p ↦ raw N (T w) p * G p.1) (fun _ ↦ hp _)
    (show w < w+1 by linarith) k ((abs_of_pos hs.1).trans_lt hs.2)
  apply a.congr
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (total_of_raw (h.endpoint_raw o hn hg (hm y hy.1.le hy.2.le)).hasSum).symm
/-- At an off-site turn, each of the six coordinates is analytic in the interior marker under the bounds `N ≤ allCount` and `|G| ≤ cutCount`. -/
theorem Turn.end_six (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (hn : N ≤ allCount) (hg : ∀ a, |G a| ≤ cutCount a) :
    AnalyticSix s (fun y ↦ six N G y (T w)) := by
  have u (a : Forest) := h.end_analytic o hs hn hg (M := fun y ↦ chosen.strip y a)
    (strip_power a) (fun _ l r ↦ small_strip l r a)
  exact ⟨analyticAt_const,analyticAt_const,h.end_analytic o hs hn hg (M := chosen.marker)
    (marker_power Power.identity) (fun _ l r ↦ small_marker l r),u leaf,u twig,u two⟩

theorem iso_bound (a c : Forest) : |iso a c| ≤ cutCount c := by
  refine le_trans ?_ (cutCount_one c)
  unfold iso
  split <;> norm_num
/-- At an off-site turn the site block is analytic in the marker throughout `(0,w)` for every depth choice. -/
theorem Turn.end_block (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) : AnalyticBlock s (siteBlock k (T w)) := by
  let l (y : ℝ) := (((unitSix.scale chosen.j).plus
    ((six blueCount (iso leaf) y (T w)).scale (chosen.e*chosen.y))).plus
    ((six blueCount (iso twig) y (T w)).scale (chosen.h*chosen.c))).plus
    ((six blueCount (iso two) y (T w)).scale (chosen.b*chosen.d))
  have m (c : Forest) := h.end_six o hs blue_sub (iso_bound c)
  have g : AnalyticSix s (fun _ ↦ unitSix) := by constructor <;> exact analyticAt_const
  have r : AnalyticSix s l := (((g.scale chosen.j).plus
    ((m leaf).scale (chosen.e*chosen.y))).plus ((m twig).scale (chosen.h*chosen.c))).plus
    ((m two).scale (chosen.b*chosen.d))
  have j : ∀ᶠ y in 𝓝 s, six allCount (iso nil) y (T w) = pureSix y (T w) ∧
      l y = lastSix y (T w) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    have t : y ∈ Icc 0 w := ⟨hy.1.le,hy.2.le⟩
    have a := h.left_shapes (hy.2.le.trans h.small) chosen
    have b (c : Forest) := h.fixed_six o blue_sub (iso_bound c) y t
    have e : ∀ᶠ x in 𝓝[<] w, six allCount (iso nil) y (T x) = pureSix y (T x) ∧
        (((unitSix.scale chosen.j).plus
          ((six blueCount (iso leaf) y (T x)).scale (chosen.e*chosen.y))).plus
          ((six blueCount (iso twig) y (T x)).scale (chosen.h*chosen.c))).plus
          ((six blueCount (iso two) y (T x)).scale (chosen.b*chosen.d)) = lastSix y (T x) := by
      filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy.2)] with x hx he
      obtain ⟨u,v,_,p,q⟩ := h.regular.small_shapes hx.1 hy.1 (show y < x from he).le
        (hy.2.le.trans h.small) hx.2.1
      rw [u,v,p,q]
      exact ⟨rfl,rfl⟩
    have z : LeftSix w (fun _ ↦ unitSix) := continuousWithinAt_const
    have cut := (((z.scale (continuousWithinAt_const (b := chosen.j))).plus
      ((b leaf).scale (continuousWithinAt_const (b := chosen.e*chosen.y)))).plus
      ((b twig).scale (continuousWithinAt_const (b := chosen.h*chosen.c)))).plus
      ((b two).scale (continuousWithinAt_const (b := chosen.b*chosen.d)))
    exact ⟨(h.fixed_six o le_rfl (iso_bound nil) y t).eq a.1 (e.mono fun _ g ↦ g.1),
      cut.eq a.2.1 (e.mono fun _ g ↦ g.2)⟩
  have b := (h.end_six o hs le_rfl (iso_bound nil)).congr
    (B := fun y ↦ pureSix y (T w)) (j.mono fun _ g ↦ g.1)
  have a := r.congr (B := fun y ↦ lastSix y (T w)) (j.mono fun _ g ↦ g.2)
  have q := h.end_six o hs blue_sub (G := chosen.blue) fun c ↦ by
    rw [blue,abs_of_pos (positive _)]
    exact (price_range _).2.trans (cutCount_one _)
  refine ⟨analyticAt_const,q.scale _,?_,a.scale _⟩
  cases k with
  | none => exact b.scale _
  | some d => constructor <;> exact analyticAt_const

def endRhs (k : Option ℕ) (a c : Forest) (t s : ℝ) :=
  (siteBlock k t s).rhs s (sourceVector k a c s t) (anchored k true (node c a) t)

/-- Division at the actual promoted site in the endpoint slice. -/
theorem Turn.end_order (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest)
    (p : (siteBlock k (T w) s).Pivots) (z : siteDiv k (T w) s = 0)
    (nz : deriv (siteDiv k (T w)) s ≠ 0) (n : ℕ) :
    let A := fun y ↦ (stateA k true (node c a) y (T w)).val
    let F := siteDiv k (T w)
    iteratedDeriv n A s =
      (iteratedDeriv (n+1) (endRhs k a c (T w)) s - ∑ i ∈ Finset.range n,
        (Nat.choose (n+1) (i+2) : ℝ) * iteratedDeriv (i+2) F s *
          iteratedDeriv (n+1-(i+2)) A s) / ((n+1 : ℕ) * deriv F s) := by
  have j := h.end_block o hs k
  have d : AnalyticAt ℝ (siteDiv k (T w)) s :=
    (redDiv_analytic (T w) hs.1).sub (analytic_J (j.solve p zeroSix 1) (T w))
  have m := h.end_six o hs le_rfl (label_bound k true (node c a))
  refine cancel_order ?_ z d m.val nz n
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,j.near p] with y hy q
  exact (siteBlock k (T w) y).residual q (h.end_red o hy k true (node c a))
    (h.end_transfer o hy k a c)

def endRed (k : Option ℕ) (u : Forest) (t s : ℝ) :=
  chosen.J s t (stateW k false u s t) - chosen.cs s t * anchored k false u t

/-- Exact labels use the pure-red root and its simple divisor. -/
theorem Turn.end_red_order (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (u : Forest) (n : ℕ) :
    let A := fun y ↦ (stateA k false u y (T w)).val
    let F := redDiv (T w)
    let s := p (T w)
    iteratedDeriv n A s =
      (iteratedDeriv (n+1) (endRed k u (T w)) s - ∑ i ∈ Finset.range n,
        (Nat.choose (n+1) (i+2) : ℝ) * iteratedDeriv (i+2) F s *
          iteratedDeriv (n+1-(i+2)) A s) / ((n+1 : ℕ) * deriv F s) := by
  have l := (p_bounds h.size_pos h.upper).1
  have a := h.end_six o ⟨l,o.small⟩ le_rfl (label_bound k false u)
  refine cancel_order (D := redDiv (T w)) (s := p (T w)) ?_
    (sub_eq_zero.mpr (small_zero h.size_pos h.upper))
    (redDiv_analytic _ l) a.val (redDiv_simple h.size_pos h.upper) n
  filter_upwards [Ioo_mem_nhds l o.small] with y hy
  exact (h.end_red o hy k false u).value.symm
/-- At an off-site turn, the exact label recurrence for `stateW` extends to the endpoint size at every interior marker. -/
theorem Turn.end_exact_state (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest) :
    stateW k false (node c a) s (T w) = Six.withStart 0 (T w)
      ((stateA k false a s (T w)).cat (stateK none false c s (T w))) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have m := (h.leftA o l k false a).cat (h.leftK o l none false c)
  rw [scale_eq]
  refine (h.leftW o l k false (node c a)).eq (m.scale h.flat.continuousWithinAt) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  rw [h.regular.exact_state hx.1 hs.1.le (show s < x from le).le,scale_eq]
/-- At an off-site turn, the promoted parent recurrence for `stateK` extends to the endpoint size at every interior marker. -/
theorem Turn.end_promoted_parent (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (k : Option ℕ) (a c : Forest) :
    stateK k true (node c a) s (T w) =
      ((stateW k true (node c a) s (T w)).scale chosen.x).plus
        ((((stateA k true (node c a) s (T w)).cat (lastSix s (T w))).plus
          (knownVector k a c s (T w))).scale (T w)) := by
  have l : s ∈ Icc 0 w := ⟨hs.1.le,hs.2.le⟩
  have v (p : Weights) := h.left_shapes (hs.2.le.trans h.small) p
  have r : LeftSix w (fun x ↦ knownVector k a c s (T x)) := by
    have m := (h.leftA o l k false a).cat (v (lastPrices (uEvent false c))).2.1
    have q := (v (wholePrices (labelObs k true (node c a)))).2.2
    refine (m.plus (left_sum ?_)).plus q
    intro p _
    exact (h.leftA o l k false p.2).cat (v (lastPrices (uEvent true p.1))).2.1
  have q := ((h.leftA o l k true (node c a)).cat (v chosen).2.1).plus r
  have b := (h.leftW o l k true (node c a)).scale (continuousWithinAt_const (b := chosen.x))
  refine (h.leftK o l k true (node c a)).eq (b.plus (q.scale h.flat.continuousWithinAt)) ?_
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx le
  exact h.regular.promoted_parent hx.1 hs.1 (show s < x from le).le
    (hs.2.le.trans h.small) hx.2.1 k a c

end
end Domino.Motif.Eight

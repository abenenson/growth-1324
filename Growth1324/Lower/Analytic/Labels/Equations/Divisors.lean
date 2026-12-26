module

public import Growth1324.Lower.Analytic.Labels.Equations.AnalyticCoordinates

/-! # The two analytic cancellation divisors -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


/-- The marker-dependent block at a fixed size. -/
def siteBlock (k : Option ℕ) (t s : ℝ) : Block :=
  ⟨t,(six blueCount chosen.blue s t).scale t,feedbackBlock k s t,(lastSix s t).scale t⟩

def siteDiv (k : Option ℕ) (t s : ℝ) := (siteBlock k t s).divisor s

def siteNum (k : Option ℕ) (a c : Forest) (t s : ℝ) :=
  (siteBlock k t s).rhs s (sourceVector k a c s t)
    (total allCount (labelObs k true (node c a)) t (chosen.marker 0))

structure AnalyticBlock (s : ℝ) (M : ℝ → Block) : Prop where
  size : AnalyticAt ℝ (fun y ↦ (M y).t) s
  q : AnalyticSix s (fun y ↦ (M y).Q)
  r : AnalyticSix s (fun y ↦ (M y).R)
  z : AnalyticSix s (fun y ↦ (M y).Z)

variable {T Y : ℝ → ℝ} {x s w : ℝ} {M : ℝ → Block}

theorem Regular.analytic_block (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) (k : Option ℕ) :
    AnalyticBlock s (siteBlock k (T x)) := by
  obtain ⟨a,b⟩ := h.analytic_shapes hx hs sm hi
  refine ⟨analyticAt_const,(h.analytic_six hx hs blue_sub weight_blue).scale _,?_,b.scale _⟩
  cases k with
  | none => exact a.scale _
  | some d => constructor <;> exact analyticAt_const

theorem AnalyticBlock.den (h : AnalyticBlock s M) {r : ℝ → ℝ} (a : AnalyticAt ℝ r s) :
    AnalyticAt ℝ (fun y ↦ (M y).den (r y)) s := by
  exact (analyticAt_const.sub h.q.empty).sub (a.mul (analyticAt_const.add h.z.empty))

theorem AnalyticBlock.valDen (h : AnalyticBlock s M) :
    AnalyticAt ℝ (fun y ↦ (M y).valDen) s := by
  exact analyticAt_const.sub (h.r.val.mul analyticAt_const)

theorem AnalyticBlock.near (h : AnalyticBlock s M) (p : (M s).Pivots) :
    ∀ᶠ y in 𝓝 s, (M y).Pivots := by
  exact ((h.den h.r.empty).continuousAt.eventually_ne p.1).and
    ((h.valDen.continuousAt.eventually_ne p.2.1).and
      ((h.den h.r.val).continuousAt.eventually_ne p.2.2))

theorem AnalyticBlock.coeff (h : AnalyticBlock s M) {f : Six → ℝ}
    (q : AnalyticAt ℝ (fun y ↦ f (M y).Q) s) (z : AnalyticAt ℝ (fun y ↦ f (M y).Z) s) :
    AnalyticAt ℝ (fun y ↦ (M y).coeff f) s := by
  exact q.add (h.r.val.mul z)

theorem AnalyticBlock.solve (h : AnalyticBlock s M) (p : (M s).Pivots)
    (B : Six) (v : ℝ) : AnalyticSix s (fun y ↦ (M y).solve B v) := by
  have g := h.den h.r.empty
  have d := h.den h.r.val
  have e : AnalyticAt ℝ (fun y ↦ (M y).empty B) s :=
    analyticAt_const.div g p.1
  have k : AnalyticAt ℝ (fun y ↦ (M y).ke B) s :=
    (analyticAt_const.add h.z.empty).mul e
  have j : AnalyticAt ℝ (fun y ↦ (M y).single B) s :=
    ((((analyticAt_const.add ((h.size.mul e).mul h.q.empty)).add (e.mul h.q.single)).add
      (h.r.empty.mul ((e.mul h.z.single).add ((h.size.mul e).mul h.z.empty)))).add
      (h.r.single.mul k)).div g p.1
  have u : AnalyticAt ℝ (fun y ↦ (M y).kj B) s :=
    ((analyticAt_const.mul j).add (e.mul h.z.single)).add ((j.add (h.size.mul e)).mul h.z.empty)
  have c := h.coeff (f := Six.empty) h.q.empty h.z.empty
  have l : AnalyticAt ℝ (fun y ↦ (M y).lastPart B v) s :=
    (((analyticAt_const.add (h.r.l.mul k)).add ((h.size.mul analyticAt_const).mul c)).add
      (analyticAt_const.mul (h.coeff h.q.l h.z.l))).div d p.2.2
  have a := l.add (h.size.mul (analyticAt_const (v := v)))
  refine ⟨e,j,?_,l,?_,?_⟩
  · exact (analyticAt_const.add (analyticAt_const.mul (h.coeff h.q.val h.z.val))).div
      h.valDen p.2.1
  · exact (((analyticAt_const.add (h.r.tree.mul k)).add
      (((h.size.mul analyticAt_const).mul a).mul c)).add
      (analyticAt_const.mul (h.coeff h.q.tree h.z.tree))).div d p.2.2
  exact (((((analyticAt_const.add (h.r.ll.mul k)).add (h.r.l.mul u)).add
    ((h.size.mul a).mul c)).add (a.mul (h.coeff h.q.single h.z.single))).add
    (analyticAt_const.mul (h.coeff h.q.ll h.z.ll))).div d p.2.2

theorem analytic_J {A : ℝ → Six} (h : AnalyticSix s A) (t : ℝ) :
    AnalyticAt ℝ (fun y ↦ chosen.J y t (A y)) s := by
  have i : AnalyticAt ℝ (fun y ↦ y) s := analyticAt_id
  have d : AnalyticAt ℝ (fun y ↦ chosen.dt y t) s :=
    analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add i)).add
      (((i.mul analyticAt_const).mul analyticAt_const).div analyticAt_const x_pos.ne'))
  have m : AnalyticAt ℝ (fun y ↦ chosen.dll y t) s :=
    analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add i)).add
      (((i.mul analyticAt_const).mul analyticAt_const).div analyticAt_const x_pos.ne'))
  have l : AnalyticAt ℝ (fun y ↦ chosen.dl y t) s :=
    (analyticAt_const.mul (analyticAt_const.add (i.mul analyticAt_const))).add
      (analyticAt_const.mul ((analyticAt_const.mul d).add m))
  exact ((h.val.add (l.mul h.l)).add (d.mul h.tree)).add (m.mul h.ll)

theorem Regular.analytic_divisor (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) (k : Option ℕ)
    (p : (siteBlock k (T x) s).Pivots) :
    AnalyticAt ℝ (siteDiv k (T x)) s := by
  have j := (h.analytic_block hx hs sm hi k).solve p zeroSix 1
  exact (redDiv_analytic (T x) hs.1).sub (analytic_J j (T x))

theorem Regular.site_equation (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) (k : Option ℕ) (a c : Forest)
    (p : (siteBlock k (T x) s).Pivots) :
    siteNum k a c (T x) =ᶠ[𝓝 s]
      siteDiv k (T x) * seriesAt (labelObs k true (node c a)) (T x) := by
  have n := (h.analytic_block hx hs sm hi k).near p
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,n] with y hy u
  have z := h.transfer_eq hx hy.1 hy.2.le (hy.2.le.trans sm) hi k a c
  have g := label_weight k true (node c a)
  rw [Pi.mul_apply,← h.six_site g hx hy.1.le hy.2.le]
  exact (siteBlock k (T x) y).residual u (h.red g hx hy.1 hy.2.le) z

/-- The simple-site recursion costs one extra marker derivative. -/
theorem Regular.site_order (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) (k : Option ℕ) (a c : Forest)
    (p : (siteBlock k (T x) s).Pivots) (z : siteDiv k (T x) s = 0)
    (nz : deriv (siteDiv k (T x)) s ≠ 0) (n : ℕ) :
    let B := seriesAt (labelObs k true (node c a)) (T x)
    let D := siteDiv k (T x)
    iteratedDeriv n B s =
      (iteratedDeriv (n+1) (siteNum k a c (T x)) s - ∑ i ∈ Finset.range n,
        (Nat.choose (n+1) (i+2) : ℝ) * iteratedDeriv (i+2) D s *
          iteratedDeriv (n+1-(i+2)) B s) / ((n+1 : ℕ) * deriv D s) := by
  exact cancel_order (h.site_equation hx hs sm hi k a c p) z
    (h.analytic_divisor hx hs sm hi k p)
    (h.analytic_site (label_weight k true (node c a)) hx ((abs_of_pos hs.1).trans_lt hs.2))
    nz n

theorem Regular.site_cancel (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : s ∈ Ioo 0 x) (sm : x ≤ 1) (hi : T x < 1/5) (k : Option ℕ) (a c : Forest)
    (p : (siteBlock k (T x) s).Pivots) (z : siteDiv k (T x) s = 0) :
    total allCount (labelObs k true (node c a)) (T x) (chosen.marker 0) =
      chosen.J s (T x) ((siteBlock k (T x) s).solve (sourceVector k a c s (T x)) 0) /
        chosen.cs s (T x) := by
  have e := cancel_site (h.site_equation hx hs sm hi k a c p) z
  have pos : 0 < chosen.cs s (T x) :=
    mul_pos (mul_pos x_pos (h.interior x hx).2.2.1) (by have := hs.1; positivity)
  rw [eq_div_iff pos.ne',mul_comm]
  exact (sub_eq_zero.mp e).symm

end
end Domino.Motif.Eight

module

public import Growth1324.Lower.Analytic.Equations.FiniteSums

/-! # The six red equations on actual signed shuffle sums

`Regular.red` uses a finite layer for each degree and a separate
summability proof for each coordinate. `RedLaw.cancel` evaluates the
undivided identity at a zero of the red divisor.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights
noncomputable section

variable {G : Obs} {s t x w : ℝ} {T Y : ℝ → ℝ}

def six (N : Forest → Forest → ℕ) (G : Obs) (s t : ℝ) :=
  chosen.initial s (total N G t)

structure RedLaw (s t : ℝ) (A W : Six) (base : ℝ) : Prop where
  empty : A.empty = W.empty
  single : A.single = W.single + t * W.empty
  last : A.l = W.l + t * A.val
  tree : A.tree = W.tree + t * chosen.y * A.l
  two : A.ll = W.ll + t * A.l
  value : (chosen.H s t - chosen.cs s t) * A.val =
    chosen.J s t W - chosen.cs s t * base

private theorem peel {M L : Obs} {k : ℝ}
    (a : Sums allCount G t M) (b : Sums allCount G t L)
    (e : chosen.step t M = k • L) :
    total allCount G t M = total blueCount G t M + k * total allCount G t L := by
  have v : Sums allCount G t (chosen.step t M) := e.symm ▸ b.smul k
  rw [total_red G t a v, e, total_smul]

private theorem red_value (hs : s ≠ 0)
    (a : Sums allCount G t (chosen.marker s))
    (b : Sums allCount G t (chosen.marker 0))
    (l : Sums allCount G t (chosen.strip s leaf))
    (u : Sums allCount G t (chosen.strip s twig))
    (d : Sums allCount G t (chosen.strip s two)) :
    total allCount G t (chosen.marker s) = total blueCount G t (chosen.marker s) +
      ((t*(1+chosen.ell*s)+chosen.cs s t) * total allCount G t (chosen.marker s) +
        t*chosen.leafExtra s * total allCount G t (chosen.strip s leaf) +
        chosen.dt s t * total allCount G t (chosen.strip s twig) +
        chosen.dll s t * total allCount G t (chosen.strip s two) -
        chosen.cs s t * total allCount G t (chosen.marker 0)) := by
  have eqn := chosen.step_eq s t x_pos.ne' hs
  have z : Sums allCount G t (chosen.step t (chosen.marker s)) := by
    rw [eqn]
    exact ((((a.smul _).add (l.smul _)).add (u.smul _)).add (d.smul _)).sub (b.smul _)
  refine (total_red G t a z).trans ?_
  rw [eqn]
  congr 1
  simp only [total, map_add, map_sub, map_smul, smul_eq_mul]
  exact (((((a.hasSum.mul_left _).add (l.hasSum.mul_left _)).add
    (u.hasSum.mul_left _)).add (d.hasSum.mul_left _)).sub (b.hasSum.mul_left _)).tsum_eq

theorem Regular.red (h : Regular T Y w) (hg : LinearWeight G) (hx : x ∈ Set.Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) :
    RedLaw s (T x) (six allCount G s (T x)) (six blueCount G s (T x))
      (total allCount G (T x) (chosen.marker 0)) := by
  have a := h.slices hg hx (small_marker hs.le le)
  have b := h.slices hg hx (small_marker le_rfl hx.1.le)
  have l := h.slices hg hx (small_strip hs.le le leaf)
  have u := h.slices hg hx (small_strip hs.le le twig)
  have d := h.slices hg hx (small_strip hs.le le two)
  have e := h.slices hg hx (small_iso hx.1.le nil)
  have z := h.slices hg hx (small_iso hx.1.le leaf)
  have eq : chosen.step (T x) (iso nil) = (0 : Obs) := by
    funext p
    change T x * chosen.insert p (iso nil) = 0
    rw [insert_empty, mul_zero]
  have emp : total allCount G (T x) (iso nil) = total blueCount G (T x) (iso nil) := by
    have k : Sums allCount G (T x) (chosen.step (T x) (iso nil)) := by simp [eq, Sums]
    simpa [eq, total] using total_red G (T x) e k
  have last := peel (k := T x) l a
    (funext fun p ↦ congrArg (T x * ·) (chosen.insert_l s p))
  have tree := peel (k := T x * chosen.y) u l (by
    funext p
    change T x * chosen.insert p (chosen.strip s twig) = T x * chosen.y * chosen.strip s leaf p
    rw [insert_tree, mul_assoc])
  have dbl := peel (k := T x) d l
    (funext fun p ↦ congrArg (T x * ·) (chosen.insert_ll s p))
  refine ⟨emp, ?_, last, tree, dbl, ?_⟩
  · exact (peel (k := T x) z e
      (funext fun p ↦ congrArg (T x * ·) (chosen.insert_single p))).trans (by rw [emp]; rfl)
  have v := red_value hs.ne' a b l u d
  rw [tree, dbl, last] at v
  simp only [six, initial, H, J, dl]
  linear_combination v

theorem RedLaw.cancel {A W : Six} {base : ℝ} (h : RedLaw s t A W base)
    (zero : chosen.H s t = chosen.cs s t) :
    chosen.J s t W = chosen.cs s t * base := by
  have v := h.value
  rw [zero, sub_self, zero_mul] at v
  exact sub_eq_zero.mp v.symm

/-- Evaluate the source at a red cancellation site. Only the strictly
positive marker coefficient occurs in the denominator. -/
def atRed (G : Obs) (s t : ℝ) :=
  chosen.J s t (six blueCount G s t) / chosen.cs s t

theorem Regular.cancel_pair (h : Regular T Y w) (hg : LinearWeight G)
    (hx : x ∈ Set.Ioo 0 w) (hs : 0 < s) (le : s ≤ x)
    (zero : chosen.H s (T x) = chosen.cs s (T x)) :
    HasSum (fun p ↦ T x ^ size p * reference p * G p.1) (atRed G s (T x)) := by
  have k : 0 < chosen.cs s (T x) :=
    mul_pos (mul_pos x_pos (h.interior x hx).2.2.1) (by positivity)
  rw [atRed, (h.red hg hx hs le).cancel zero, mul_div_cancel_left₀ _ k.ne']
  simpa only [marker_zero, mul_one] using
    h.total_pair hg hx (small_marker le_rfl hx.1.le)

open Filter Topology in
theorem Regular.heavy_at_red (h : Regular T Y w) (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Set.Iio w) w)
    {m : Menu} (t : Frozen m) {z b D : ℝ} (hz : 0 < z)
    (hb : b < t.baseline z (T w)) (p J : ℝ → ℝ)
    (site : ∀ᶠ x in 𝓝[<] w, 0 < p x ∧ p x ≤ x ∧
      chosen.H (p x) (T x) = chosen.cs (p x) (T x))
    (eval : ∀ᶠ x in 𝓝[<] w, J x = atRed (mark t b) (p x) (T x))
    (der : HasDerivWithinAt J D (Set.Iio w) w) (pos : 0 < D) : ¬ t.Small z := by
  refine h.heavy_of_slope hw ht t hz hb J ?_ der pos
  filter_upwards [site, eval, self_mem_nhdsWithin] with x hx e lx
  obtain ⟨a, b', c⟩ := hx
  exact e.trans (h.cancel_pair (weight_mark t b) ⟨a.trans_le b', lx⟩ a b' c).tsum_eq.symm

theorem small_zero (ht : 0 < t) (hu : t ≤ 1/5) :
    chosen.H (p t) t = chosen.cs (p t) t := by
  have hp := (p_bounds ht hu).1
  have eq := factor ht.le hu hp.ne'
  rw [sub_self, zero_mul] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    (v_bounds ht.le hu).1.ne')).resolve_left hp.ne')

theorem small_cont (ht : 0 < t) (hu : t ≤ 1/5) : ContinuousAt p t := by
  have nz : chosen.U t + Real.sqrt (disc t) ≠ 0 := by
    intro e
    have hv := (v_bounds ht.le hu).1
    simp [v, e] at hv
  unfold p v
  apply ContinuousAt.mul
  · fun_prop
  refine continuousAt_const.div ?_ nz
  unfold disc U L
  fun_prop

open Filter Topology in
theorem Regular.heavy_small (h : Regular T Y w) (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Set.Iio w) w)
    (hu : T w ≤ 1/5) (hp : p (T w) < w)
    {m : Menu} (t : Frozen m) {z b D : ℝ} (hz : 0 < z)
    (hb : b < t.baseline z (T w)) (J : ℝ → ℝ)
    (eval : ∀ᶠ x in 𝓝[<] w, J x = atRed (mark t b) (p (T x)) (T x))
    (der : HasDerivWithinAt J D (Set.Iio w) w) (pos : 0 < D) : ¬ t.Small z := by
  obtain ⟨a, ha⟩ := exists_between hw
  have ct := ht.continuousWithinAt
  have tp := (h.interior a ha).2.2.1.trans (h.upper ct ha)
  have l := ((small_cont tp hu).tendsto.comp ct.tendsto).eventually_lt
    (tendsto_id.mono_left nhdsWithin_le_nhds) hp
  refine h.heavy_at_red hw ht t hz hb (p ∘ T) J ?_ eval der pos
  filter_upwards [l, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with x hx lx ax
  have xt := (h.interior x ⟨ax,lx⟩).2.2.1
  have xu := (h.upper ct ⟨ax,lx⟩).le.trans hu
  exact ⟨(p_bounds xt xu).1, hx.le, small_zero xt xu⟩

end
end Domino.Motif.Eight

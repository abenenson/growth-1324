module

public import Growth1324.Lower.Analytic.Series.LocalParameter
public import Mathlib.Topology.Order.Monotone

/-! # Continuation of positive sums on an increasing analytic curve

`continue_sum` propagates an actual sum identity from a right germ at
zero up to every interior point. The value function need not have
positive Taylor coefficients.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Set
noncomputable section

variable {ι : Type} {F : ι → ℝ → ℝ → ℝ} {u v Y : ℝ → ℝ} {w : ℝ}

/-- Closure under substitution of two nonnegative power series. -/
def PositiveTerms (F : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ {r : ℝ} {u v : ℝ → ℝ}, Power r u → Power r v →
    ∀ i, Power r (fun x ↦ F i (u x) (v x))

private theorem shifts (hu : AnalyticAt ℝ u 0)
    (hn : ∀ᶠ x in 𝓝 0, ∀ n, 0 ≤ iteratedDeriv n u x) :
    ∃ r > 0, ∀ᶠ x in 𝓝 0, ∀ s ≤ r, Power s (fun y ↦ u (x+y)) := by
  obtain ⟨r, hr, h⟩ := uniform_taylor hu
  refine ⟨r, hr, ?_⟩
  filter_upwards [h, hn] with x hx nx s hs
  exact ⟨tCoeff u x, fun n ↦ div_nonneg (nx n) (Nat.cast_nonneg _),
    fun y hy ↦ hx y (hy.trans_le hs)⟩

private theorem extend_zero (hF : PositiveTerms F) (a : AnalyticAt ℝ u 0)
    (b : AnalyticAt ℝ v 0) (d : AnalyticAt ℝ Y 0)
    (hn : ∀ᶠ x in 𝓝 0, ∀ n,
      0 ≤ iteratedDeriv n u x ∧ 0 ≤ iteratedDeriv n v x)
    (h : ∀ᶠ x in 𝓝[<] 0, HasSum (fun i ↦ F i (u x) (v x)) (Y x)) :
    ∀ᶠ x in 𝓝 0, HasSum (fun i ↦ F i (u x) (v x)) (Y x) := by
  obtain ⟨r, hr, A⟩ := shifts a (hn.mono fun x hx n ↦ (hx n).1)
  obtain ⟨s, hs, B⟩ := shifts b (hn.mono fun x hx n ↦ (hx n).2)
  obtain ⟨t, ht, D⟩ := uniform_taylor d
  let R := min (min r s) t
  have hR : 0 < R := lt_min (lt_min hr hs) ht
  have G := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  obtain ⟨x, ⟨⟨⟨⟨ax, bx⟩, dx⟩, gx⟩, lx⟩, nx⟩ :=
    ((((((A.and B).and D).and G).and (lt_mem_nhds (neg_lt_zero.mpr hR))).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin).exists
  change x < 0 at nx
  have p := hF (ax R ((min_le_left _ _).trans (min_le_left _ _)))
    (bx R ((min_le_left _ _).trans (min_le_right _ _)))
  have g : ∀ᶠ y in 𝓝 (0 : ℝ), HasSum (fun i ↦ F i (u (x+y)) (v (x+y))) (Y (x+y)) := by
    have l : Tendsto (fun y ↦ x+y) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0:ℝ)))
    filter_upwards [l.eventually gx, l.eventually (gt_mem_nhds nx)] with y hy ly
    exact hy ly
  filter_upwards [lt_mem_nhds nx, gt_mem_nhds (show 0 < R+x by linarith)] with z lz hz
  have k := Power.extend (F := fun i y ↦ F i (u (x+y)) (v (x+y)))
    (f := fun y ↦ Y (x+y)) p
    (fun y hy ↦ dx y (hy.trans_le (min_le_right _ _))) g
    (sub_pos.mpr lz) (show z-x < R by linarith)
  simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    show x + (z-x) = z by ring] using k

theorem extend_left (hF : PositiveTerms F) (a : AnalyticAt ℝ v w)
    (b : AnalyticAt ℝ Y w) (hw : 0 < w) (hp : 0 < v w) (hd : 0 < deriv v w)
    (h : ∀ᶠ x in 𝓝[<] w, HasSum (fun i ↦ F i x (v x)) (Y x)) :
    ∀ᶠ x in 𝓝 w, HasSum (fun i ↦ F i x (v x)) (Y x) := by
  obtain ⟨c, hc, hn⟩ := bend_positive a hw hp hd
  apply bend_near hc
  have hu := bend_analytic (show 0 < (c-w)^2 - 2*0 by simpa using pow_pos (sub_pos.mpr hc) 2)
  rw [← bend_zero hc] at a b
  exact extend_zero hF hu (a.comp hu) (b.comp hu) hn ((bend_left hc).eventually h)

theorem propagate {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, P x)
    (step : ∀ x ∈ Ioo 0 w, (∀ᶠ y in 𝓝[<] x, P y) → ∀ᶠ y in 𝓝 x, P y) :
    ∀ x ∈ Ioo 0 w, P x := by
  intro x hx
  by_contra bad
  let S := {y | y ∈ Ioo 0 w ∧ ¬ P y}
  have ne : S.Nonempty := ⟨x, hx, bad⟩
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have l : u ∈ lowerBounds S :=
    fun _ hy ↦ le_of_not_gt fun lt ↦ hy.2 (hu' ⟨hy.1.1, lt⟩)
  have bd : BddBelow S := ⟨_, l⟩
  have a := hu.trans_le (le_csInf ne l)
  have b := (csInf_le bd (show x ∈ S from ⟨hx, bad⟩)).trans_lt hx.2
  have prev : ∀ᶠ y in 𝓝[<] (sInf S), P y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a)]
      with y hy py
    change y < sInf S at hy
    by_contra e
    exact hy.not_ge (csInf_le bd (show y ∈ S from ⟨⟨py, hy.trans b⟩, e⟩))
  have good := step _ ⟨a, b⟩ prev
  exact (mem_closure_iff_frequently.mp (csInf_mem_closure ne bd))
    (good.mono fun _ gy ey ↦ ey.2 gy)

theorem continue_sum (hF : PositiveTerms F)
    (ha : ∀ x ∈ Ioo 0 w, AnalyticAt ℝ v x ∧ AnalyticAt ℝ Y x ∧ 0 < v x ∧ 0 < deriv v x)
    (h : ∀ᶠ x in 𝓝[>] 0, HasSum (fun i ↦ F i x (v x)) (Y x)) :
    ∀ x ∈ Ioo 0 w, HasSum (fun i ↦ F i x (v x)) (Y x) := by
  apply propagate h
  intro x hx
  obtain ⟨a,b,hp,hd⟩ := ha x hx
  exact extend_left hF a b hx.1 hp hd

/-- Endpoint passage uses finite partial sums and pointwise order. -/
theorem endpoint_sum {f : ℝ → ι → ℝ} {a : ι → ℝ} {A : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, Tendsto (fun x ↦ f x i) (𝓝[<] w) (𝓝 (a i)))
    (hY : Tendsto Y (𝓝[<] w) (𝓝 A))
    (h : ∀ᶠ x in 𝓝[<] w, HasSum (f x) (Y x) ∧ ∀ i, f x i ∈ Icc 0 (a i)) :
    HasSum a A := by
  have l (s : Finset ι) : ∑ i ∈ s, a i ≤ A := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum s (fun i _ ↦ ht i)) hY ?_
    filter_upwards [h] with x hx
    exact (hx.1.summable.sum_le_tsum s fun i _ ↦ (hx.2 i).1).trans_eq hx.1.tsum_eq
  have hs := summable_of_sum_le (f := a) ha l
  have b : ∑' i, a i ≤ A := le_of_tendsto hs.hasSum (Eventually.of_forall l)
  have c : A ≤ ∑' i, a i := by
    apply le_of_tendsto hY
    filter_upwards [h] with x hx
    exact hasSum_le (fun i ↦ (hx.2 i).2) hx.1 hs.hasSum
  exact (le_antisymm b c) ▸ hs.hasSum

end
end Domino.Motif.Eight

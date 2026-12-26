module

public import Growth1324.Lower.Markers.States.MarkerCone

@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

variable {I : Set ℝ} {G : Obs} {A : ℝ → Six} {t w D : ℝ} {T Y : ℝ → ℝ}

theorem MarkerK.series {ι : Type} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (k : ∀ i, MarkerK I (F i))
    (hs : ∀ x ∈ I, HasSum (fun i ↦ F i x) (f x)) : MarkerK I f := by
  refine ⟨fun x hx ↦ hasSum_le (fun i ↦ (k i).nn x hx) hasSum_zero (hs x hx),
    fun x hx y hy e ↦ hasSum_le (fun i ↦ (k i).mono hx hy e) (hs x hx) (hs y hy),hI,?_⟩
  intro x hx y hy a b ha hb hab
  exact hasSum_le (fun i ↦ (k i).cv.2 hx hy ha hb hab) (hs _ (hI hx hy ha hb hab))
    (((hs x hx).mul_left a).add ((hs y hy).mul_left b))

structure SixK (I : Set ℝ) (A : ℝ → Six) : Prop where
  e : MarkerK I (fun s ↦ (A s).empty)
  j : MarkerK I (fun s ↦ (A s).single)
  v : MarkerK I (fun s ↦ (A s).val)
  l : MarkerK I (fun s ↦ (A s).l)
  tr : MarkerK I (fun s ↦ (A s).tree)
  ll : MarkerK I (fun s ↦ (A s).ll)

theorem SixK.scale (k : SixK I A) (ht : 0 ≤ t) :
    SixK I (fun s ↦ (A s).scale t) :=
  let c := MarkerK.const k.e.cv.1 ht
  ⟨c.mul k.e,c.mul k.j,c.mul k.v,c.mul k.l,c.mul k.tr,c.mul k.ll⟩

theorem blue_K (hI : Convex ℝ I) (hi : I ⊆ Ici 0) (ht : 0 ≤ t)
    (hg : ∀ f, 0 ≤ G f) (hs : ∀ s ∈ I, BlueSum s t G (A s)) : SixK I A := by
  have m (L : ℝ → Obs) (hL : ∀ f, MarkerK (Ici 0) (fun s ↦ L s f))
      (a : ℝ → ℝ) (ha : ∀ s ∈ I, HasSum (weighed blueCount G (L s) t) (a s)) :
      MarkerK I a := by
    exact MarkerK.series (F := fun z s ↦ weighed blueCount G (L s) t z) hI
      (fun z ↦ (MarkerK.const hI (mul_nonneg (blue_raw_nn ht z) (hg _))).mul
        ((hL z.2).restrict hi hI)) ha
  have j (r f : Forest) : MarkerK (Ici 0) (fun _ ↦ iso r f) :=
    MarkerK.const (convex_Ici _) (by unfold iso; split <;> norm_num)
  exact ⟨m (fun _ ↦ iso nil) (j nil) _ (fun s h ↦ (hs s h).e),
    m (fun _ ↦ iso leaf) (j leaf) _ (fun s h ↦ (hs s h).j),
    m chosen.marker marker_K _ (fun s h ↦ (hs s h).v),
    m (fun s ↦ chosen.strip s leaf) (strip_K leaf) _ (fun s h ↦ (hs s h).l),
    m (fun s ↦ chosen.strip s twig) (strip_K twig) _ (fun s h ↦ (hs s h).tr),
    m (fun s ↦ chosen.strip s two) (strip_K two) _ (fun s h ↦ (hs s h).ll)⟩

theorem six_K (ht : 0 ≤ t) (hg : ∀ f, 0 ≤ G f)
    (hs : ∀ s ∈ Ico 0 w, BlueSum s t G (six blueCount G s t)) :
    SixK (Ico 0 w) (fun s ↦ six blueCount G s t) :=
  blue_K (convex_Ico _ _) (fun _ h ↦ h.1) ht hg hs

theorem Turn.six_K (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hg : ∀ f, 0 ≤ G f) (bound : ∀ f, |G f| ≤ cutCount f) :
    SixK (Ico 0 w) (fun s ↦ six blueCount G s (T w)) :=
  Eight.six_K h.size_pos.le hg fun _ hs ↦ h.blue_sum o ⟨hs.1,hs.2.le⟩ bound

theorem Turn.siteQ_K (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    SixK (Ioo 0 w) (siteQ (T w)) :=
  (blue_K (G := chosen.blue) (A := fun s ↦ six blueCount chosen.blue s (T w)) (convex_Ioo _ _)
    (fun _ hs ↦ hs.1.le) h.size_pos.le (fun _ ↦ (positive _).le)
    (fun _ hs ↦ h.blue_sum o (Ioo_subset_Icc_self hs) blue_abs_cut)).scale h.size_pos.le

theorem Turn.priced_K (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    SixK (Ioo 0 w) (fun s ↦ pricedSix (siteQ (T w) s) (siteZ (T w) s)) := by
  apply blue_K (convex_Ioo _ _) (fun _ hs ↦ hs.1.le) h.size_pos.le
    (G := T w • (chosen.x • chosen.blue + lastExtra))
    (fun a ↦ mul_nonneg h.size_pos.le (priced_last_nonneg a))
  intro s hs
  have e (Q Z : Six) : pricedSix (Q.scale (T w)) (Z.scale (T w)) =
      ((Q.scale chosen.x).plus Z).scale (T w) := by
    simp only [pricedSix,Six.plus,Six.scale,Six.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  rw [siteQ,siteZ,e]
  exact (((h.blue_sum o (Ioo_subset_Icc_self hs) blue_abs_cut).scale chosen.x).add
    (h.end_last_sum o hs)).scale (T w)

end
end Domino.Motif.Eight

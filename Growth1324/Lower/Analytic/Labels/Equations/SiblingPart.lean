module

public import Growth1324.Lower.Analytic.Kernel.FullVectors

/-! # The sibling contribution is the only remaining source derivative -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


theorem SmoothSix.pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {A : E → Six} (h : SmoothSix z A) :
    ContDiffAt ℝ 2 (fun y ↦ Eight.pack (A y)) z := by
  exact (h.empty.prodMk (h.single.prodMk h.val)).prodMk (h.l.prodMk (h.tree.prodMk h.ll))

theorem pack_plus (P Q : Six) : pack (P.plus Q) = pack P + pack Q := by
  rfl

variable {m : Menu} (f : Frozen m) (b : ℝ) {T Y : ℝ → ℝ} {w D : ℝ}

def knownPart (x : Point) :=
  pack (finitePart b (supplements f b) x.1 x.2.1 (fullA x) (fullW x))

theorem known_smooth {z : Point} (sm : z.1 ≤ 1) (lo : 0 ≤ z.2.1) (hi : z.2.1 ≤ 1/5)
    (safe : safeAt z.1 z.2.1 z.2.2) : ContDiffAt ℝ 2 (knownPart f b) z := by
  have hs : ContDiffAt ℝ 3 (fun y : Point ↦ y.1) z := contDiffAt_fst
  have ht : ContDiffAt ℝ 3 (fun y : Point ↦ y.2.1) z := contDiffAt_snd.fst
  have h : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.1) z := ht.of_le (by norm_num)
  have a := smooth_unit.restore h ((pure_smooth hs ht sm lo hi).of_le (by norm_num))
  have l := a.scale h
  have c := l.restore h (h.mul (cut_smooth hs ht sm lo hi))
  have d := ((a.cat l).scale (contDiffAt_const (c := chosen.y))).withStart h 0
  have m : SmoothSix z (fun y ↦ lastLocal (supplements f b) y.1 y.2.1) :=
    (((smooth_unit.scale contDiffAt_const).plus (l.scale contDiffAt_const)).plus
      (d.scale contDiffAt_const)).plus ((c.scale h).scale contDiffAt_const)
  have n : SmoothSix z (fun y ↦ wholeLocal (supplements f b) y.1 y.2.1) :=
    (a.cat ((smooth_unit.scale contDiffAt_const).plus (l.scale contDiffAt_const))).plus
      (c.cat (smooth_unit.scale contDiffAt_const))
  obtain ⟨u,v,_⟩ := full_smooth sm lo hi safe
  exact ((u.scale contDiffAt_const).plus (((v.cat m).plus n).withStart h _)).pack

def siblingPart (s t : ℝ) := pack (six blueCount (siblingCost f) s t)

theorem Turn.split_direct (h : Turn T Y w D) :
    ∀ᶠ x in 𝓝[<] w, pack (directSix f b x (T x)) =
      siblingPart f x (T x) + knownPart f b (x,T x,Y x) := by
  filter_upwards [h.near] with x hx
  obtain ⟨a,u,k⟩ := hx
  have sm := a.2.le.trans h.small
  rw [← h.regular.local_eq a] at k
  obtain ⟨r,s,_⟩ := h.regular.full a a.1 le_rfl sm u k
  rw [h.regular.local_eq a] at r s
  rw [h.regular.local_split f b a sm u,r,s,pack_plus]
  rfl

def knownSlope (w t y D : ℝ) :=
  fderiv ℝ (knownPart f b) (w,t,y) (1,0,D)

theorem Turn.heavy_sibling (h : Turn T Y w D) {z : ℝ} (hz : 0 < z)
    (hb : b < f.baseline z (T w)) {P : ℝ → Packed} {V : Packed}
    (eval : ∀ᶠ x in 𝓝[<] w, P x = siblingPart f x (T x))
    (dp : HasDerivWithinAt P V (Iio w) w)
    (pos : 0 < responseSlope w (T w) (Y w) D
      (P w + knownPart f b (w,T w,Y w)) (V + knownSlope f b w (T w) (Y w) D)) :
    ¬ f.Small z := by
  have a := known_smooth f b (z := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have j := (a.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt_of_eq w h.lift rfl
  refine h.heavy_direct f b hz hb ?_ (dp.add j) pos
  filter_upwards [eval,h.split_direct f b] with x e g
  simp only [Pi.add_apply,Function.comp_apply,e,g]

end
end Domino.Motif.Eight

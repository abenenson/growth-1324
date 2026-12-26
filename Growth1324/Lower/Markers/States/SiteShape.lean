module

public import Growth1324.Lower.Markers.States.Normalization

@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

variable {I : Set ℝ} {t w D : ℝ} {T Y : ℝ → ℝ}

theorem J_coeffs_K (ht : 0 < t) (hi : Convex ℝ I) (h0 : I ⊆ Ici 0) :
    MarkerK I (fun s ↦ chosen.dl s t) ∧ MarkerK I (fun s ↦ chosen.dt s t) ∧
      MarkerK I (fun s ↦ chosen.dll s t) := by
  have aff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      MarkerK I (fun s ↦ a+s*b) :=
    (MarkerK.const hi ha).add ((MarkerK.coord hi h0).mul (MarkerK.const hi hb))
  have k := MarkerK.const hi ht.le
  have u : MarkerK I (fun s ↦ chosen.dt s t) := by
    apply k.mul
    refine (aff chosen.i (chosen.i+chosen.h*chosen.c/chosen.x)
      (by norm_num [chosen]) (by norm_num [c,chosen])).congr ?_
    intro s _
    unfold treeExtra
    ring
  have v : MarkerK I (fun s ↦ chosen.dll s t) := by
    apply k.mul
    refine (aff chosen.o (chosen.o+chosen.b*chosen.d/chosen.x)
      (by norm_num [chosen]) (by norm_num [d,chosen])).congr ?_
    intro s _
    unfold twoExtra
    ring
  have y' : 0 ≤ chosen.y := by norm_num [y,chosen]
  exact ⟨(k.mul (aff chosen.a chosen.m (by norm_num [chosen]) (by norm_num [m,y,chosen]))).add
    (k.mul (((MarkerK.const hi y').mul u).add v)),u,v⟩

theorem normalized_K {A : ℝ → Six} (ht : 0 < t) (h0 : I ⊆ Ici 0)
    (k : SixK I A) (hd : ∀ s ∈ I, 0 < 1-(A s).empty) :
    MarkerK I (fun s ↦ chosen.J s t (normalizedVec t (A s))) := by
  obtain ⟨a,b,c⟩ := J_coeffs_K ht k.e.cv.1 h0
  have u := MarkerK.const k.e.cv.1 ht.le
  have v := MarkerK.const k.e.cv.1 (show 0 ≤ chosen.y by norm_num [y,chosen])
  have g := k.e.geom hd
  have l := ((u.mul k.e).add k.l).mul g
  have f := l.add u
  have tr := ((((u.mul v).mul f).mul k.e).add k.tr).mul g
  have ll := ((((u.mul f).mul k.e).add (f.mul k.j)).add k.ll).mul g
  exact ((k.v.add (a.mul l)).add (b.mul tr)).add (c.mul ll)

theorem feedback_K (ht : 0 < t) (hu : t ≤ 1/5) (hw : w ≤ 1) (i : Option ℕ) :
    MarkerK (Ioo 0 w) (fun s ↦ (feedbackBlock i s t).val /
      (1-(feedbackBlock i s t).val*chosen.x)) := by
  have cv : Convex ℝ (Ioo 0 w) := convex_Ioo _ _
  cases i with
  | some d =>
    simp only [feedbackBlock,zeroSix,zero_div]
    exact MarkerK.const cv le_rfl
  | none =>
    have a := mul_pos (k_pos_small ht hu) (add_pos one_pos (p_bounds ht hu).1)
    have b := (MarkerK.const cv a.le).mul (MarkerK.coord cv fun _ hs ↦ hs.1.le)
    have m : ∀ s ∈ Ioo 0 w, 0 < 1-k t*(1+p t)*s := by
      intro s hs
      linarith only [k_two_p ht hu,mul_pos (k_pos_small ht hu) (p_bounds ht hu).1,
        mul_le_of_le_one_right a.le (hs.2.le.trans hw)]
    refine ((MarkerK.const cv (mul_pos ht (v_bounds ht.le hu).1).le).mul (b.geom m)).congr ?_
    intro s hs
    dsimp only
    rw [← mul_div_assoc,mul_one,← rho_none ht hu (hs.2.le.trans hw)]
    rfl

theorem Turn.unit_response_convex (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (i : Option ℕ) : ConvexOn ℝ (Ioo 0 w)
      (fun s ↦ chosen.J s (T w) ((siteBlock i (T w) s).solve zeroSix 1)) := by
  let r := fun s ↦ (feedbackBlock i s (T w)).val
  let A := fun s ↦ blend (siteQ (T w) s) (siteZ (T w) s) (r s)
  have a := h.siteQ_K o
  have b := h.priced_K o
  have c := feedback_K h.size_pos h.upper h.small i
  have k : SixK (Ioo 0 w) A :=
    ⟨a.e.add (c.mul b.e),a.j.add (c.mul b.j),a.v.add (c.mul b.v),
     a.l.add (c.mul b.l),a.tr.add (c.mul b.tr),a.ll.add (c.mul b.ll)⟩
  have d (s : ℝ) (hs : s ∈ Ioo 0 w) : 0 < 1-r s*chosen.x :=
    (h.site_forms o (hs.2.le.trans h.small) i).2.2.1
  have e (s : ℝ) (hs : s ∈ Ioo 0 w) : 0 < 1-(A s).empty := by
    have j : 0 < responseDen (siteQ (T w) s) (siteZ (T w) s) (r s) :=
      (h.site_forms o (hs.2.le.trans h.small) i).2.2.2
    rw [blend_den _ _ (d s hs)] at j
    exact pos_of_mul_pos_right j (d s hs).le
  refine (normalized_K (I := Ioo 0 w) h.size_pos (fun _ hs ↦ hs.1.le) k e).cv.congr ?_
  intro s hs
  dsimp only
  rw [unit_response]
  exact congrArg (chosen.J s (T w)) (normalized_response (T w) (siteQ (T w) s)
    (siteZ (T w) s) (d s hs)).symm

theorem redDiv_strictConcave (ht : 0 < t) :
    StrictConcaveOn ℝ (Ioi 0) (redDiv t) := by
  have a (s : ℝ) : redDiv t s = (chosen.H 0 t-chosen.x*t) +
      s*(chosen.H 1 t-chosen.H 0 t) - chosen.x*t*(1/s) := by
    unfold redDiv H cs dl dt dll leafExtra treeExtra twoExtra
    ring
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy u v hu hv huv
  have b := mul_lt_mul_of_pos_left (reciprocal_strict.2 hx hy hxy hu hv huv) (mul_pos x_pos ht)
  simp only [smul_eq_mul,a] at b ⊢
  linear_combination b + (chosen.H 0 t-chosen.x*t)*huv

theorem Turn.site_strictConcave (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (i : Option ℕ) : StrictConcaveOn ℝ (Ioo 0 w) (siteDiv i (T w)) :=
  ((redDiv_strictConcave h.size_pos).subset (s := Ioo 0 w) (fun _ hs ↦ hs.1)
    (convex_Ioo _ _)).sub_convexOn (h.unit_response_convex o i)

end
end Domino.Motif.Eight

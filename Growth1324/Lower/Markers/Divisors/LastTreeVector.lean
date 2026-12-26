module

public import Growth1324.Lower.Markers.Divisors.UnitResponse

/-! # Endpoint nonnegativity of the priced last-tree vector and a positive lower bound for its value slot -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t : ℝ} {A B : Six} {G H M : Obs}

theorem blue_raw_nn (ht : 0 ≤ t) (z : Pair) : 0 ≤ raw blueCount t z :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) (mass_pos _).le)
    (mass_pos _).le) (Nat.cast_nonneg _)

theorem six_nonneg (ht : 0 ≤ t) (hs : 0 ≤ s) (hg : ∀ a, 0 ≤ G a) :
    (six blueCount G s t).NN := by
  have iso' (a b : Forest) : 0 ≤ iso a b := by unfold iso; split <;> norm_num
  have u (a b : Forest) : 0 ≤ chosen.strip s a b := by
    induction b with
    | nil => exact le_rfl
    | node c f _ ih =>
      rw [strip]
      exact add_nonneg (iso' _ _) (mul_nonneg (add_nonneg zero_le_one
        (mul_nonneg (slope c).le hs)) ih)
  have nn {L : Obs} (hl : ∀ a, 0 ≤ L a) : 0 ≤ total blueCount G t L := by
    apply tsum_nonneg
    intro n
    rw [raw_slice]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (mul_nonneg (blue_raw_nn ht z) (hg _)) (hl _)
  exact ⟨nn (iso' nil),nn (iso' leaf),nn (fun a ↦ zero_le_one.trans (marker_mono hs le_rfl a).1),
    nn (u leaf),nn (u twig),nn (u two)⟩

structure BlueSum (s t : ℝ) (G : Obs) (A : Six) : Prop where
  e : HasSum (weighed blueCount G (iso nil) t) A.empty
  j : HasSum (weighed blueCount G (iso leaf) t) A.single
  v : HasSum (weighed blueCount G (chosen.marker s) t) A.val
  l : HasSum (weighed blueCount G (chosen.strip s leaf) t) A.l
  tr : HasSum (weighed blueCount G (chosen.strip s twig) t) A.tree
  ll : HasSum (weighed blueCount G (chosen.strip s two) t) A.ll

theorem Turn.blue_sum (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) (hg : ∀ a, |G a| ≤ cutCount a) :
    BlueSum s (T w) G (six blueCount G s (T w)) := by
  have m {L : Obs} (hl : ∀ a, |L a| ≤ chosen.marker w a) :
      HasSum (weighed blueCount G L (T w)) (total blueCount G (T w) L) := by
    have z := (h.endpoint_raw o blue_sub hg hl).hasSum
    rw [total_of_raw z]
    exact z
  exact ⟨m (small_iso h.pos.le nil),m (small_iso h.pos.le leaf),m (small_marker hs.1 hs.2),
    m (small_strip hs.1 hs.2 leaf),m (small_strip hs.1 hs.2 twig),m (small_strip hs.1 hs.2 two)⟩

theorem BlueSum.scale (h : BlueSum s t G A) (c : ℝ) : BlueSum s t (c • G) (A.scale c) := by
  have m {L : Obs} {a : ℝ} (k : HasSum (weighed blueCount G L t) a) :
      HasSum (weighed blueCount (c • G) L t) (c*a) := by
    apply (k.mul_left c).congr_fun
    intro z
    simp only [weighed, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨m h.e,m h.j,m h.v,m h.l,m h.tr,m h.ll⟩

theorem BlueSum.add (h : BlueSum s t G A) (k : BlueSum s t H B) :
    BlueSum s t (G+H) (A.plus B) := by
  have m {L : Obs} {a b : ℝ} (u : HasSum (weighed blueCount G L t) a)
      (v : HasSum (weighed blueCount H L t) b) :
      HasSum (weighed blueCount (G+H) L t) (a+b) := by
    apply (u.add v).congr_fun
    intro z
    simp only [weighed, Pi.add_apply, mul_add, add_mul]
  exact ⟨m h.e k.e,m h.j k.j,m h.v k.v,m h.l k.l,m h.tr k.tr,m h.ll k.ll⟩

theorem BlueSum.eq (h : BlueSum s t G A) : six blueCount G s t = A := by
  simp only [six, initial, total_of_raw h.e, total_of_raw h.j, total_of_raw h.v,
    total_of_raw h.l, total_of_raw h.tr, total_of_raw h.ll]

theorem Turn.six_val_ge (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) (ha : BlueSum s (T w) G A) (hg : ∀ a, 0 ≤ G a) : G nil ≤ A.val := by
  have b := h.blue_sum o hs (iso_bound nil)
  rw [blank_six] at b
  have c := (b.scale (G nil)).v
  change HasSum _ (G nil*1) at c
  rw [mul_one] at c
  refine hasSum_le (fun z ↦ ?_) c ha.v
  have m : (G nil • iso nil) z.1 ≤ G z.1 := by
    simp only [Pi.smul_apply,smul_eq_mul,iso]
    split
    · rename_i e
      rw [e,mul_one]
    · rw [mul_zero]; exact hg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (blue_raw_nn h.size_pos.le z))
    (zero_le_one.trans (marker_mono hs.1 hs.2 z.2).1)

theorem priced_last_nonneg (a : Forest) : 0 ≤ (chosen.x • chosen.blue + lastExtra) a := by
  simp only [lastExtra, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = nil
  · subst a
    rw [show chosen.blue nil = 1 from rfl]
    norm_num [iso,leaf,twig,two,chosen]
  by_cases l : a = leaf
  · subst a
    rw [price_leaf]
    norm_num [iso,leaf,twig,two,y,chosen]
  by_cases f : a = twig
  · subst a
    rw [price_twig]
    norm_num [iso,leaf,twig,two,c,chosen]
  by_cases j : a = two
  · subst a
    rw [price_two]
    norm_num [iso,leaf,twig,two,d,chosen]
  simp only [iso,ite_eq_right e,ite_eq_right l,ite_eq_right f,ite_eq_right j,mul_zero,add_zero]
  exact (mul_pos x_pos (positive _)).le

theorem priced_last_nil : (chosen.x • chosen.blue + lastExtra) nil = chosen.x+chosen.j := by
  simp [lastExtra,iso,leaf,twig,two,show chosen.blue nil = 1 from rfl]

theorem Turn.end_last_sum (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) : BlueSum s (T w) lastExtra (lastSix s (T w)) := by
  have b (a : Forest) := h.blue_sum o (Ioo_subset_Icc_self hs) (iso_bound a)
  have n := b nil
  rw [blank_six] at n
  have cut := (((n.scale chosen.j).add ((b leaf).scale (chosen.e*chosen.y))).add
    ((b twig).scale (chosen.h*chosen.c))).add ((b two).scale (chosen.b*chosen.d))
  let L (x : ℝ) := (((unitSix.scale chosen.j).plus
    ((six blueCount (iso leaf) s (T x)).scale (chosen.e*chosen.y))).plus
    ((six blueCount (iso twig) s (T x)).scale (chosen.h*chosen.c))).plus
    ((six blueCount (iso two) s (T x)).scale (chosen.b*chosen.d))
  have z : LeftSix w (fun _ ↦ unitSix) := continuousWithinAt_const
  have a (g : Forest) := h.fixed_six o blue_sub (iso_bound g) s (Ioo_subset_Icc_self hs)
  have lc : LeftSix w L := (((z.scale (continuousWithinAt_const (b := chosen.j))).plus
    ((a leaf).scale (continuousWithinAt_const (b := chosen.e*chosen.y)))).plus
    ((a twig).scale (continuousWithinAt_const (b := chosen.h*chosen.c)))).plus
    ((a two).scale (continuousWithinAt_const (b := chosen.b*chosen.d)))
  have e : L w = lastSix s (T w) := by
    apply lc.eq (h.left_shapes (hs.2.le.trans h.small) chosen).2.1
    filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with x hx he
    obtain ⟨_,v,_,p,q⟩ := h.regular.small_shapes hx.1 hs.1 (show s < x from he).le
      (hs.2.le.trans h.small) hx.2.1
    unfold L
    rw [v,p,q]
    rfl
  rw [← e]
  exact cut

theorem Turn.end_last_six (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) : lastSix s (T w) = six blueCount lastExtra s (T w) :=
  (h.end_last_sum o hs).eq.symm

theorem Six.NN.scale (h : A.NN) (ht : 0 ≤ t) : (A.scale t).NN :=
  ⟨mul_nonneg ht h.e,mul_nonneg ht h.j,mul_nonneg ht h.v,mul_nonneg ht h.l,
    mul_nonneg ht h.tr,mul_nonneg ht h.ll⟩

theorem Turn.siteQ_pos (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) : (siteQ (T w) s).NN ∧ T w ≤ (siteQ (T w) s).val := by
  have hg (a : Forest) : 0 ≤ chosen.blue a := (positive _).le
  have hi := Ioo_subset_Icc_self hs
  have m := h.six_val_ge o hi (h.blue_sum o hi blue_abs_cut) hg
  rw [show chosen.blue nil = 1 from rfl] at m
  exact ⟨(six_nonneg h.size_pos.le hs.1.le hg).scale h.size_pos.le,
    le_mul_of_one_le_right h.size_pos.le m⟩

theorem Turn.priced_pos (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) :
    (pricedSix (siteQ (T w) s) (siteZ (T w) s)).NN ∧
    T w*(chosen.x+chosen.j) ≤ (pricedSix (siteQ (T w) s) (siteZ (T w) s)).val := by
  have hi := Ioo_subset_Icc_self hs
  have a := ((h.blue_sum o hi blue_abs_cut).scale chosen.x).add (h.end_last_sum o hs)
  have m := h.six_val_ge o hi a priced_last_nonneg
  rw [priced_last_nil] at m
  have n := six_nonneg h.size_pos.le hs.1.le priced_last_nonneg
  rw [a.eq] at n
  have e (t : ℝ) (Q Z : Six) : pricedSix (Q.scale t) (Z.scale t) =
      ((Q.scale chosen.x).plus Z).scale t := by
    simp only [pricedSix,Six.plus,Six.scale,Six.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  rw [siteQ,siteZ,e]
  exact ⟨n.scale h.size_pos.le, mul_le_mul_of_nonneg_left m h.size_pos.le⟩

end
end Domino.Motif.Eight

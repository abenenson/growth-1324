module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.SeriesVectors

/-! # The constants of one site, and joins of exact rows

`KitRel n s z` lists what the constants of a site must enclose. It does not ask that
the marker lies inside the open interval. The evaluator stores the size times the completed state. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The constants of a site -/

/-- The value of an optional list entry. No entry stands for the zero vector. -/
def May (n m : ℕ) (s : ℝ) (o : Option V6) (A : ℝ → Six) : Prop :=
  match o with
  | none => ∀ y, A y = zeroSix
  | some V => VecRel (Rel n m s) V (lift A)

theorem May.weaken (P : PackLaws) {n m l : ℕ} {s : ℝ} {o : Option V6} {A : ℝ → Six} (h : May n m s o A)
    (le : l ≤ m) : May n l s o A := by
  cases o with
  | none => exact h
  | some V => exact vec_weaken P h le

structure KitRel (n : ℕ) (s : ℝ) (z : Kit) : Prop where
  p : z.p = par n
  small : n ≤ 1000
  pos : 0 < n
  x : Rel n n s z.x fun _ ↦ chosen.x
  t : Rel n n s z.t fun _ ↦ τ
  ty : Rel n n s z.ty fun _ ↦ τ*chosen.y
  dl : Rel n n s z.dl fun y ↦ chosen.dl y τ
  dt : Rel n n s z.dt fun y ↦ chosen.dt y τ
  dll : Rel n n s z.dll fun y ↦ chosen.dll y τ
  cs : Rel n n s z.cs fun y ↦ chosen.cs y τ
  ics : Rel 1 1 s z.ics fun _ ↦ 1/chosen.cs s τ
  last : ∀ c u, May n n s (look (uFour c u) z.last) fun y ↦ lastLocal (lastPrices (uEvent c u)) y τ
  whole : ∀ k c u, May n n s (look (labelFour k c u) z.whole) fun y ↦
    (wholeLocal (wholePrices (labelObs k c u)) y τ).scale τ

/-! ## 2. Joins, completions and parents -/

section Site
variable (P : PackLaws) {n m : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (hm : m ≤ n)
include P Z hm

theorem J_rel {W : V6} {A : ℝ → Six} (h : VecRel (Rel n m s) W (lift A)) :
    Rel n m s (z.J W) fun y ↦ chosen.J y τ (A y) := by
  have r := P.add hm (P.add hm (P.add hm h.val (P.mul Z.small hm (P.weaken Z.dl hm) h.l))
    (P.mul Z.small hm (P.weaken Z.dt hm) h.tree)) (P.mul Z.small hm (P.weaken Z.dll hm) h.ll)
  unfold Kit.J
  rw [Z.p]
  exact r

theorem rest_rel {h b : Pk} {H : ℝ → ℝ} {v u : ℝ} (hh : Rel n m s h H) (hb : Rel 1 1 u b fun _ ↦ v) :
    Rel n m s (z.rest h b) fun y ↦ H y-chosen.cs y τ*v := by
  have r := P.sub hm hh (P.mul Z.small hm (P.weaken Z.cs hm) (P.lift (m := m) (s := s) Z.pos hb))
  unfold Kit.rest
  rw [Z.p]
  exact r

/-- The stored completion is the size times the completed state. -/
theorem fill_rel {W : V6} {v : Pk} {A : ℝ → Six} {V : ℝ → ℝ} (h : VecRel (Rel n m s) W (lift A))
    (hv : Rel n m s v V) :
    VecRel (Rel n m s) (z.fill W v) (lift fun y ↦ (Eight.restore τ (V y) (A y)).scale τ) := by
  have t := P.weaken Z.t hm
  have ty := P.weaken Z.ty hm
  have e := P.mul Z.small hm t h.empty
  have u := P.mul Z.small hm t hv
  have l := P.mul Z.small hm t (P.add hm h.l u)
  have a := P.mul Z.small hm t (P.add hm h.single e)
  have b := P.add hm (P.mul Z.small hm t h.tree) (P.mul Z.small hm ty l)
  have c := P.add hm (P.mul Z.small hm t h.ll) (P.mul Z.small hm t l)
  have b' : Rel n m s _ fun y ↦ τ*((A y).tree+τ*chosen.y*((A y).l+τ*V y)) :=
    P.congr b (.of_eq (funext fun y ↦ by
      change τ*(A y).tree+τ*chosen.y*(τ*((A y).l+τ*V y)) = _
      ring))
  have c' : Rel n m s _ fun y ↦ τ*((A y).ll+τ*((A y).l+τ*V y)) :=
    P.congr c (.of_eq (funext fun y ↦ by
      change τ*(A y).ll+τ*(τ*((A y).l+τ*V y)) = _
      ring))
  unfold Kit.fill
  rw [Z.p]
  exact ⟨P.tight e,P.tight a,P.tight u,P.tight l,P.tight b',P.tight c'⟩

/-- The stored parent vector is the discounted state plus the size times the two known terms. -/
theorem parent_sum {W T : V6} {L H : Option V6} {Wf Af Lf Hf : ℝ → Six}
    (hW : VecRel (Rel n m s) W (lift Wf)) (hT : VecRel (Rel n m s) T (lift fun y ↦ (Af y).scale τ))
    (hL : May n m s L Lf) (hH : May n m s H fun y ↦ (Hf y).scale τ) :
    VecRel (Rel n m s) (tightV z.p (also z (more z (scaleV z.p z.x W) T L) H))
      (lift fun y ↦ ((Wf y).scale chosen.x).plus ((((Af y).cat (Lf y)).plus (Hf y)).scale τ)) := by
  have w : VecRel (Rel n m s) (scaleV (par n) z.x W) (lift fun y ↦ (Wf y).scale chosen.x) :=
    vec_scale P Z.small hm (P.weaken Z.x hm) hW
  have q : VecRel (Rel n m s) (more z (scaleV z.p z.x W) T L)
      (lift fun y ↦ ((Wf y).scale chosen.x).plus (((Af y).scale τ).cat (Lf y))) := by
    cases L with
    | none =>
      change VecRel (Rel n m s) (scaleV z.p z.x W) _
      rw [Z.p]
      refine vec_near P w (.of_eq (funext fun y ↦ ?_))
      have e : Lf y = zeroSix := hL y
      rw [e,cat_none,plus_none]
    | some V =>
      change VecRel (Rel n m s) (plusV z.p (scaleV z.p z.x W) (catV z.p T V)) _
      rw [Z.p]
      exact vec_plus P hm w (vec_cat P Z.small hm hT hL)
  have r : VecRel (Rel n m s) (also z (more z (scaleV z.p z.x W) T L) H)
      (lift fun y ↦ (((Wf y).scale chosen.x).plus (((Af y).scale τ).cat (Lf y))).plus ((Hf y).scale τ)) := by
    cases H with
    | none =>
      refine vec_near P q (.of_eq (funext fun y ↦ ?_))
      have e : (Hf y).scale τ = zeroSix := hH y
      rw [e,plus_none]
    | some V =>
      have j := vec_plus P hm q hH
      rw [← Z.p] at j
      exact j
  have f := vec_tight P (vec_near P r (.of_eq (funext fun y ↦ parent_out _ _ _ _ _ _)))
  rw [← Z.p] at f
  exact f

variable (hs : s ∈ Ioo 0 actual.marker)
include hs

/-- The joined state of an exact label. -/
theorem join_rel {k : Option ℕ} {a c : Forest} {T C : V6}
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (stateA k false a y τ).scale τ))
    (hC : VecRel (Rel n m s) C (lift fun y ↦ stateK none false c y τ)) :
    VecRel (Rel n m s) (catV z.p T C) (lift fun y ↦ stateW k false (.node c a) y τ) := by
  rw [Z.p]
  refine vec_near P (A := fun y ↦ ((stateA k false a y τ).scale τ).cat (stateK none false c y τ))
    (vec_cat P Z.small hm hT hC) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  have e := actual.cert.turn.end_exact_state actual.cert.off hy k a c
  rw [scale_eq] at e
  rw [cat_out]
  exact e.symm

/-- The parent vector of an exact label. -/
theorem parent_vec {k : Option ℕ} {a c : Forest} {W T : V6} {L H : Option V6}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ stateW k false (.node c a) y τ))
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (stateA k false a y τ).scale τ))
    (hL : May n m s L fun y ↦ lastLocal (lastPrices (uEvent false c)) y τ)
    (hH : May n m s H fun y ↦ (wholeLocal (wholePrices (labelObs k false (.node c a))) y τ).scale τ) :
    VecRel (Rel n m s) (tightV z.p (also z (more z (scaleV z.p z.x W) T L) H))
      (lift fun y ↦ stateK k false (.node c a) y τ) := by
  refine vec_near P (parent_sum P Z hm (Af := fun y ↦ stateA k false a y τ)
    (Hf := fun y ↦ wholeLocal (wholePrices (labelObs k false (.node c a))) y τ) hW hT hL hH) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (actual.cert.turn.end_exact_parent actual.cert.off hy k a c).symm

/-- The joined state of the empty label at depth `d`. Its input is the parent vector of the gate `d`. -/
theorem deep_join {d : ℕ} {T C : V6} (hT : VecRel (Rel n m s) T (lift fun y ↦ (fullAt y).scale τ))
    (hC : VecRel (Rel n m s) C (lift fun y ↦ six blueCount (priced (gate d)) y τ)) :
    VecRel (Rel n m s) (catV z.p T C) (lift fun y ↦ stateW (some d) false .nil y τ) := by
  rw [Z.p]
  refine vec_near P (A := fun y ↦ ((fullAt y).scale τ).cat (six blueCount (priced (gate d)) y τ))
    (vec_cat P Z.small hm hT hC) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  rw [cat_out]
  exact (actual.cert.turn.end_initial_state actual.cert.off hy d).symm

/-- The parent vector of the empty label at depth `d`. -/
theorem deep_parent {d : ℕ} {W T : V6} {L H : Option V6}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ stateW (some d) false .nil y τ))
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (fullAt y).scale τ))
    (hL : May n m s L fun y ↦ lastLocal (lastPrices (gate d)) y τ)
    (hH : May n m s H fun y ↦ (wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ).scale τ) :
    VecRel (Rel n m s) (tightV z.p (also z (more z (scaleV z.p z.x W) T L) H))
      (lift fun y ↦ stateK (some d) false .nil y τ) := by
  refine vec_near P (parent_sum P Z hm (Af := fullAt)
    (Hf := fun y ↦ wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ) hW hT hL hH) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (actual.cert.turn.end_initial_parent actual.cert.off hy d).symm

/-- The size times the completed state, from any cell of its value coordinate. -/
theorem state_rel {k : Option ℕ} {u : Forest} {W : V6} {v : Pk}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ stateW k false u y τ))
    (hv : Rel n m s v fun y ↦ (stateA k false u y τ).val) :
    VecRel (Rel n m s) (z.fill W v) (lift fun y ↦ (stateA k false u y τ).scale τ) := by
  refine vec_near P (fill_rel P Z hm hW hv) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact congrArg (Six.scale τ) (actual.cert.turn.end_red actual.cert.off hy k false u).restore_eq.symm

/-- `J W - cs * anchor` is the red divisor times the value coordinate. -/
theorem residual_rel {k : Option ℕ} {u : Forest} {W : V6} {b : Pk} {r : ℝ}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ stateW k false u y τ))
    (hb : Rel 1 1 r b fun _ ↦ anchored k false u τ) :
    Rel n m s (z.rest (z.J W) b) fun y ↦ redDiv τ y*(stateA k false u y τ).val := by
  refine P.congr (rest_rel P Z hm (J_rel P Z hm hW) hb) ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact (actual.cert.turn.end_red actual.cert.off hy k false u).value.symm

/-- The value coordinate where the red divisor is not zero. -/
theorem value_rel (nz : redDiv τ s ≠ 0) {inv : Pk} (hi : Rel n m s inv fun y ↦ (redDiv τ y)⁻¹)
    {k : Option ℕ} {u : Forest} {W : V6} {b : Pk} {r : ℝ}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ stateW k false u y τ))
    (hb : Rel 1 1 r b fun _ ↦ anchored k false u τ) :
    Rel n m s (valueAt z inv (z.J W) b) fun y ↦ (stateA k false u y τ).val := by
  have e := residual_rel P Z hm hs hW hb
  have v := P.tight (P.mul Z.small hm (P.tight e) hi)
  unfold valueAt
  rw [Pk.strict_eq,Z.p]
  refine P.congr v ?_
  filter_upwards [(redDiv_analytic τ hs.1).continuousAt.eventually_ne nz] with y hy
  change redDiv τ y*(stateA k false u y τ).val*(redDiv τ y)⁻¹ = _
  rw [mul_comm (redDiv τ y)]
  exact mul_inv_cancel_right₀ hy _
end Site

end
end Domino.Motif.Eight.Arith.Pack

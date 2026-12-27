import Tests.Paper.ResponseEquation
import Tests.Paper.SlopeRange

/-! # Section 5.4, the formula (46), (eq:slope), for the slope D

The statistic Ω(y) = A_{μ*}(1) and the numbers 𝓛_y(·)/𝗄_y are functions of y on 0 < y < y₀. Each of
them has a limit at y₀, which is taken for its value there, and then a left derivative. The theorem
writes the left derivative D of Ω as D^ex plus one term for each rate. -/
namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six Point Packed LinearWeight Tracks tangent responseMap frozenEvents
  parentValues itemAlong knownAlong knownPart blueCount sourceForm)
open Domino.Motif.Eight.Trajectory (actual)
open Finset Filter Topology
open Set (Ioo Iio)
noncomputable section

/-! ### Left derivatives at y₀ -/

/-- The function f has a limit L at y₀ from the left, and f with the value L at y₀ has the left
derivative D there. -/
def LeftDerivative (f : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ L, HasDerivWithinAt (Function.update f y₀ L) D (Iio y₀) y₀

/-- The left derivative D is determined by f. -/
theorem leftDerivative_unique {f : ℝ → ℝ} {D D' : ℝ} (h : LeftDerivative f D)
    (h' : LeftDerivative f D') : D = D' := by
  obtain ⟨L,h⟩ := h
  obtain ⟨L',h'⟩ := h'
  have lim {L D : ℝ} (h : HasDerivWithinAt (Function.update f y₀ L) D (Iio y₀) y₀) :
      Tendsto f (𝓝[<] y₀) (𝓝 L) := by
    have t := h.continuousWithinAt.tendsto
    rw [Function.update_self] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Function.update_of_ne (ne_of_lt hx) _ _
  have e : L = L' := tendsto_nhds_unique (lim h) (lim h')
  subst e
  exact (uniqueDiffWithinAt_Iio y₀).eq_deriv _ h h'

private theorem left_of_tracks {F G : ℝ → ℝ} {D : ℝ} (h : Tracks y₀ F G)
    (d : HasDerivAt G D y₀) : LeftDerivative F D := by
  obtain ⟨l,e,p,u,v,k⟩ := h
  refine ⟨G y₀,?_⟩
  rw [d.unique k]
  refine v.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [p,self_mem_nhdsWithin] with x a b
    rw [Function.update_of_ne (ne_of_lt b),a]
  · rw [Function.update_self,u]

private theorem model_deriv {F G : ℝ → ℝ} (h : Tracks y₀ F G) : HasDerivAt G (deriv G y₀) y₀ := by
  obtain ⟨_,_,_,_,_,k⟩ := h
  exact k.differentiableAt.hasDerivAt

/-! ### The functions N -/

/-- The labels Ĝ ≠ G whose promotion is G. -/
def before (G : Forest) : Finset Forest := {G' ∈ labels | G' ≠ G ∧ promote G' = G}

/-- N^≥_{G,i} - N⁼_{G,i} - ∑ N^≥_{Ĝ,i}, the counting function of the rate r^>_{G,i} in (45),
(eq:events). The sum runs over the labels Ĝ ≠ G whose promotion is G. -/
def Nrest (G : Forest) (i : ℕ) (T : Forest) : ℝ :=
  Nge G i T - Neq G i T - ∑ G' ∈ before G, Nge G' i T

private theorem before_ne {G G' : Forest} (ne : G ≠ .nil) (h : G' ∈ before G) : G' ≠ .nil := by
  obtain ⟨-,-,p⟩ := mem_filter.mp h
  rintro rfl
  exact ne p.symm

private theorem children_before {G : Forest} (ne : G ≠ .nil) (i : ℕ) (v : Forest → ℝ) :
    (law.rates i).children G v = ∑ G' ∈ before G, v G' := by
  change ∑ u ∈ labels.erase .nil, (if promote u = G then v u else 0) = _
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [before,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨h,m⟩,p⟩
    refine ⟨m,?_,p⟩
    rintro rfl
    exact (promote_lt h).ne (congrArg nodes p)
  · rintro ⟨m,-,p⟩
    refine ⟨⟨?_,m⟩,p⟩
    rintro rfl
    exact ne p.symm

private theorem equal_weight (G : Forest) (i : ℕ) :
    (fun T ↦ ϖstar T * Neq G i T) = Eight.atParent false G i := by
  funext T
  rw [star_eq,Neq_eq]
  rfl

private theorem rest_weight {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    (fun T ↦ ϖstar T * Nrest G i T) = fun T ↦ Eight.atParent true G i T -
      Eight.atParent false G i T - ∑ G' ∈ before G, Eight.atParent true G' i T := by
  funext T
  have s : ∑ G' ∈ before G, Nge G' i T = ∑ G' ∈ before G, Eight.vEvent true G' i T :=
    sum_congr rfl fun G' h ↦ Nge_eq (before_ne ne h) i T
  rw [Nrest,s,star_eq,Neq_eq,Nge_eq ne]
  simp only [Eight.atParent,mul_sub,mul_sum]

private theorem weight_event (a : Bool) (G : Forest) (i : ℕ) :
    LinearWeight (Eight.atParent a G i) := (Eight.cut_weight (Eight.v_range a G i)).blue

private theorem weight_sub {F G : Forest → ℝ} (hF : LinearWeight F) (hG : LinearWeight G) :
    LinearWeight (fun T ↦ F T - G T) := by
  obtain ⟨K,hK,f⟩ := hF
  obtain ⟨M,hM,g⟩ := hG
  refine ⟨K + M,add_nonneg hK hM,fun p ↦ ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (f p) (g p))

private theorem weight_add {F G : Forest → ℝ} (hF : LinearWeight F) (hG : LinearWeight G) :
    LinearWeight (fun T ↦ F T + G T) := by
  obtain ⟨K,hK,f⟩ := hF
  obtain ⟨M,hM,g⟩ := hG
  refine ⟨K + M,add_nonneg hK hM,fun p ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (f p) (g p))

private theorem weight_sum (I : Finset Forest) {F : Forest → Forest → ℝ}
    (h : ∀ G, LinearWeight (F G)) : LinearWeight (fun T ↦ ∑ G ∈ I, F G T) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun p ↦ ?_⟩
    simp only [sum_empty,abs_zero,zero_mul,le_refl]
  | insert G I hG ih =>
    simp only [sum_insert hG]
    exact weight_add (h G) ih

private theorem weight_rest {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    LinearWeight (fun T ↦ ϖstar T * Nrest G i T) := by
  rw [rest_weight ne]
  exact weight_sub (weight_sub (weight_event _ _ _) (weight_event _ _ _))
    (weight_sum _ fun _ ↦ weight_event _ _ _)

private theorem weight_equal (G : Forest) (i : ℕ) :
    LinearWeight (fun T ↦ ϖstar T * Neq G i T) := by
  rw [equal_weight]
  exact weight_event _ _ _

section
variable {y : ℝ}

/-- For 0 < y < y₀ and G ≠ ∅ all sums in the vectors W_{ϖ*N} with the two functions N converge. -/
theorem counts_converge (hy : y ∈ Ioo 0 y₀) {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    ∀ M ∈ observables y,
      Summable (fun p ↦ |lastTerm (θ y) (fun T ↦ ϖstar T * Neq G i T) M p|) ∧
      Summable (fun p ↦ |lastTerm (θ y) (fun T ↦ ϖstar T * Nrest G i T) M p|) := fun _ hM ↦
  have b := observable_le hy.1.le le_rfl hM
  ⟨(sum_W hy (weight_equal G i) b).summable.abs,(sum_W hy (weight_rest ne i) b).summable.abs⟩

/-! ### The vectors as combinations of the events of the library -/

private theorem parent_pack (s t : ℝ) (a : Bool) (G : Forest) (i : ℕ) :
    parentValues s t a G i = Eight.pack (Eight.six blueCount (Eight.atParent a G i) s t) := rfl

private theorem vector_combination {Θ V : ℝ → ℝ} {w x s : ℝ} (reg : Eight.Regular Θ V w)
    (hx : x ∈ Ioo 0 w) (hs : 0 ≤ s) (le : s ≤ x) (I : Finset Forest) {a b : Forest → ℝ}
    {c : Forest → Forest → ℝ} (ha : LinearWeight a) (hb : LinearWeight b)
    (hc : ∀ G, LinearWeight (c G)) (h : LinearWeight (fun T ↦ a T - b T - ∑ G ∈ I, c G T)) :
    Eight.pack (Eight.six blueCount (fun T ↦ a T - b T - ∑ G ∈ I, c G T) s (Θ x)) =
      Eight.pack (Eight.six blueCount a s (Θ x)) - Eight.pack (Eight.six blueCount b s (Θ x)) -
        ∑ G ∈ I, Eight.pack (Eight.six blueCount (c G) s (Θ x)) := by
  have p (F : Forest → ℝ) (hF : LinearWeight F) := reg.packed_sum hx hs le Eight.blue_sub hF
  have d := (p a ha).sub (p b hb)
  have r := hasSum_sum (s := I) fun G _ ↦ p (c G) (hc G)
  have k := d.sub r
  refine (p _ h).unique (k.congr_fun fun q ↦ ?_)
  simp only [Eight.packedTerm]
  rw [mul_sub,mul_sub,mul_sum,sub_smul,sub_smul,sum_smul]

private theorem equal_vector (hy : y ∈ Ioo 0 y₀) (G : Forest) (i : ℕ) :
    Eight.pack (vecW y (θ y) (fun T ↦ ϖstar T * Neq G i T)) =
      parentValues y (θ y) false G i := by
  rw [vecW_eq hy hy.1.le le_rfl (weight_equal G i),equal_weight]
  rfl

private theorem rest_vector (hy : y ∈ Ioo 0 y₀) {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    Eight.pack (vecW y (θ y) (fun T ↦ ϖstar T * Nrest G i T)) =
      parentValues y (θ y) true G i - parentValues y (θ y) false G i -
        ∑ G' ∈ before G, parentValues y (θ y) true G' i := by
  have h := weight_rest ne i
  rw [vecW_eq hy hy.1.le le_rfl h]
  rw [rest_weight ne i] at h ⊢
  simp only [parent_pack]
  exact vector_combination turn.regular hy hy.1.le le_rfl (before G) (a := Eight.atParent true G i)
    (b := Eight.atParent false G i) (c := fun G' ↦ Eight.atParent true G' i)
    (weight_event _ _ _) (weight_event _ _ _) (fun _ ↦ weight_event _ _ _) h

private theorem explicit_vector (c : ℝ) (hy : y ∈ Ioo 0 y₀)
    (h : Eight.pack (Eight.directSix law c y (θ y)) =
      Eight.siblingPart law y (θ y) + knownPart law c (y,θ y,Y y)) :
    Eight.pack (Pex c y (θ y)) = knownPart law c (y,θ y,Y y) := by
  have w : LinearWeight (fun T ↦ ϖstar T * κstar T) := by
    rw [sibling_eq]
    exact Eight.sibling_bound law
  rw [← P_direct c hy,(P_formula c (.inr ⟨y,hy.2,hy.1,le_rfl,rfl⟩)).2,
    vecW_eq hy hy.1.le le_rfl w,sibling_eq,Eight.pack_plus] at h
  exact add_left_cancel (a := Eight.siblingPart law y (θ y)) ((add_comm _ _).trans h)

/-- The response of the library is linear in the vector. -/
private theorem curve_form (hy : y ∈ Ioo 0 y₀) (Q : Packed) :
    sourceForm (y,θ y,Y y) Q = responseMap ((y,θ y,Y y),Q) :=
  Eight.sourceForm_apply (z := ((y,θ y,Y y) : Point)) hy.1 (curve_one hy)
    (θ_pos (Set.Ioo_subset_Ioc_self hy)) (curve_fifth hy).le
    (Eight.Station.safe_rect.safe (curve_region ⟨hy.1.le,hy.2.le⟩)) Q

end

/-! ### The derivatives at the turn

The point (y,θ(y),Y(y)) agrees to first order with the straight line on which t = τ is fixed and a
has the slope Y'(y₀). So the derivatives below are ∂_s + Y'(y₀)∂_a, with t and all constants
A_𝐗(1) fixed. -/

private def line : ℝ → Point := tangent y₀ (θ y₀) (Y y₀) actual.slope

private theorem line_center : line y₀ = (y₀,θ y₀,Y y₀) := Eight.tangent_center _ _ _ _

private theorem line_tracks : Tracks y₀ (fun y ↦ (y,θ y,Y y)) line := turn.tracks

private theorem response_tracks {F G : ℝ → Packed} (h : Tracks y₀ F G) :
    Tracks y₀ (fun y ↦ responseMap ((y,θ y,Y y),F y)) (fun x ↦ responseMap (line x,G x)) := by
  refine (line_tracks.pair h).map (P := responseMap) ?_
  change DifferentiableAt ℝ responseMap (line y₀,G y₀)
  rw [line_center]
  exact (Eight.response_smooth (x := ((y₀,θ y₀,Y y₀),G y₀)) turn.pos turn.small turn.size_pos
    turn.upper turn.safe).differentiableAt one_ne_zero

private theorem item_tracks (a : Bool) {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    Tracks y₀ (fun y ↦ responseMap ((y,θ y,Y y),parentValues y (θ y) a G i))
      (itemAlong line a G i) :=
  response_tracks (G := fun x ↦ frozenEvents (line x) a G i)
    (turn.event_pair actual.cert.off a G ne i)

/-- The derivative at the turn for one event of the library. -/
private def slopeOf (a : Bool) (G : Forest) (i : ℕ) : ℝ := deriv (itemAlong line a G i) y₀

private theorem equal_slope {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    LeftDerivative
      (fun y ↦ 1 / kₛ y (θ y) * 𝓛 y (vecW y (θ y) (fun T ↦ ϖstar T * Neq G i T)))
      (slopeOf false G i) := by
  have k := item_tracks false ne i
  refine left_of_tracks (k.congr ?_) (model_deriv k)
  filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
  rw [response_eq hy,equal_vector hy]

private theorem rest_slope {G : Forest} (ne : G ≠ .nil) (i : ℕ) :
    LeftDerivative
      (fun y ↦ 1 / kₛ y (θ y) * 𝓛 y (vecW y (θ y) (fun T ↦ ϖstar T * Nrest G i T)))
      (slopeOf true G i - slopeOf false G i - ∑ G' ∈ before G, slopeOf true G' i) := by
  have k := ((item_tracks true ne i).sub (item_tracks false ne i)).sub
    (Tracks.sum fun G' h ↦ item_tracks true (before_ne ne h) i)
  have d : HasDerivAt (fun x ↦ itemAlong line true G i x - itemAlong line false G i x -
      ∑ G' ∈ before G, itemAlong line true G' i x)
      (slopeOf true G i - slopeOf false G i - ∑ G' ∈ before G, slopeOf true G' i) y₀ :=
    ((model_deriv (item_tracks true ne i)).fun_sub
      (model_deriv (item_tracks false ne i))).fun_sub
      (HasDerivAt.fun_sum fun G' h ↦ model_deriv (item_tracks true (before_ne ne h) i))
  refine left_of_tracks (k.congr ?_) d
  filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
  rw [response_eq hy,rest_vector hy ne]
  simp only [← curve_form hy,map_sub,map_sum]

private theorem explicit_slope (c : ℝ) :
    LeftDerivative (fun y ↦ 1 / kₛ y (θ y) * 𝓛 y (Pex c y (θ y)))
      (deriv (knownAlong law c line) y₀) := by
  have s := Eight.known_smooth law c (z := ((y₀,θ y₀,Y y₀) : Point)) turn.small turn.size_pos.le
    turn.upper turn.safe
  have e : Tracks y₀ (fun y ↦ knownPart law c (y,θ y,Y y)) (fun x ↦ knownPart law c (line x)) := by
    refine line_tracks.map (P := knownPart law c) ?_
    rw [line_center]
    exact s.differentiableAt (by norm_num)
  have k : Tracks y₀ (fun y ↦ responseMap ((y,θ y,Y y),knownPart law c (y,θ y,Y y)))
      (knownAlong law c line) := response_tracks e
  refine left_of_tracks (k.congr ?_) (model_deriv k)
  filter_upwards [turn.split_direct law c,Ioo_mem_nhdsLT y₀_pos] with y a hy
  rw [response_eq hy,explicit_vector c hy a]

private theorem statistic_slope (c : ℝ) :
    LeftDerivative (fun y ↦ A (θ y) (μstar c) (fun _ ↦ 1))
      (Eight.endpointSlope law c y₀ (θ y₀) (Y y₀) actual.slope) := by
  have k : Tracks y₀
      (fun y ↦ responseMap ((y,θ y,Y y),Eight.pack (Eight.directSix law c y (θ y))))
      (Eight.frozenResponse law c ∘ line) :=
    response_tracks (turn.direct_pair law c actual.cert.off)
  refine left_of_tracks (k.congr ?_) (model_deriv k)
  filter_upwards [Ioo_mem_nhdsLT y₀_pos] with y hy
  rw [(eq_response c hy).2.2,response_eq hy,P_direct c hy]

/-! ### The sum over the rates -/

private theorem rates_sum (S : Bool → Forest → ℕ → ℝ) :
    Eight.signedRows law S = ∑ i ∈ range 5, ∑ G ∈ labels.erase .nil,
      (S false G i * Real.log (rEq G i / β) +
        (S true G i - S false G i - ∑ G' ∈ before G, S true G' i) *
          Real.log (rGt G i / β)) := by
  unfold Eight.signedRows
  refine sum_congr rfl fun i _ ↦ ?_
  have s : ∑ u ∈ (law.rates i).support,
      ((law.rates i).toll u * S true u i + (law.rates i).adjust u * S false u i) =
      (law.rates i).signed (fun u ↦ S false u i) (fun u ↦ S true u i) := by
    rw [Rates.signed]
    exact sum_congr rfl fun u _ ↦ by ring
  rw [s,Rates.signed_eq,Rates.disjoint]
  refine sum_congr rfl fun G hG ↦ ?_
  have hG' : G ∈ labels.erase .nil := hG
  obtain ⟨ne,mem⟩ := mem_erase.mp hG'
  have mem' : G ∈ Rule.Real.menu.labels := mem
  have base : (law.rates i).T .nil = β := by
    change law.rate true (Rule.Real.menu.label .nil) i = law.base
    rw [Rule.Real.menu.exact_label Rule.Real.menu.empty,law.virtual]
  have same : (law.rates i).r G = rEq G i := by
    change law.rate false (Rule.Real.menu.label G) i = law.rate false G i
    rw [Rule.Real.menu.exact_label mem']
  have promoted : (law.rates i).T G = rGt G i := by
    change law.rate true (Rule.Real.menu.label G) i = law.rate true G i
    rw [Rule.Real.menu.exact_label mem']
  simp only [Rates.gain,Rates.residual,base,same,promoted]
  rw [children_before ne]

/-- c = log(zβ/τ) - 10⁻⁸, the constant that Section 5 takes for (S2). -/
def cStat : ℝ := Real.log (z * β / τ) - 1/10^8

private theorem cStat_eq : cStat = Eight.beta8 law (θ y₀) := by
  have e : z = Eight.reciprocal8 := by norm_num [z,g,Eight.reciprocal8]
  rw [cStat,e]
  rfl

/-- The number D for which `printed_slope` proves the printed range is the left derivative of Ω
at y₀. -/
theorem slope_statistic :
    LeftDerivative (fun y ↦ A (θ y) (μstar cStat) (fun _ ↦ 1)) PrintedSlope.D := by
  have h := statistic_slope cStat
  rw [cStat_eq] at h ⊢
  exact h

/-- (46), (eq:slope). At t = θ(y) the statistic Ω(y) = A_{μ*}(1) has the left derivative D at y₀,
and D = D^ex + ∑ (D⁼_{G,i} log(r⁼_{G,i}/β) + D^>_{G,i} log(r^>_{G,i}/β)) over 0 ≤ i ≤ 4 and the
nonempty labels G. Here D^ex, D⁼_{G,i} and D^>_{G,i} are the left derivatives at y₀ of 𝓛_y(·)/𝗄_y at
the vectors P^ex and W_{ϖ*N} with N = N⁼_{G,i} and N = N^≥_{G,i} - N⁼_{G,i} - ∑ N^≥_{Ĝ,i}. -/
theorem eq_slope :
    ∃ (D Dex : ℝ) (Deq Dgt : Forest → ℕ → ℝ),
      LeftDerivative (fun y ↦ A (θ y) (μstar cStat) (fun _ ↦ 1)) D ∧
      LeftDerivative (fun y ↦ 1 / kₛ y (θ y) * 𝓛 y (Pex cStat y (θ y))) Dex ∧
      (∀ i ∈ range 5, ∀ G ∈ labels.erase .nil,
        LeftDerivative (fun y ↦ 1 / kₛ y (θ y) *
          𝓛 y (vecW y (θ y) (fun T ↦ ϖstar T * Neq G i T))) (Deq G i) ∧
        LeftDerivative (fun y ↦ 1 / kₛ y (θ y) *
          𝓛 y (vecW y (θ y) (fun T ↦ ϖstar T * Nrest G i T))) (Dgt G i)) ∧
      D = Dex + ∑ i ∈ range 5, ∑ G ∈ labels.erase .nil,
        (Deq G i * Real.log (rEq G i / β) + Dgt G i * Real.log (rGt G i / β)) := by
  refine ⟨Eight.endpointSlope law cStat y₀ (θ y₀) (Y y₀) actual.slope,
    deriv (knownAlong law cStat line) y₀,slopeOf false,
    fun G i ↦ slopeOf true G i - slopeOf false G i - ∑ G' ∈ before G, slopeOf true G' i,
    statistic_slope _,explicit_slope _,fun i _ G hG ↦ ?_,?_⟩
  · have ne := (mem_erase.mp hG).1
    exact ⟨equal_slope ne i,rest_slope ne i⟩
  · have e : Eight.endpointSlope law cStat y₀ (θ y₀) (Y y₀) actual.slope =
        Eight.signedRows law slopeOf + deriv (knownAlong law cStat line) y₀ :=
      turn.signed_slope law cStat actual.cert.off Eight.Trajectory.actualSmall
    rw [e,rates_sum,add_comm]

/-- 0.00101 < D < 0.00104 for the left derivative D of Ω at y₀. -/
theorem slope_range : ∃ D, LeftDerivative (fun y ↦ A (θ y) (μstar cStat) (fun _ ↦ 1)) D ∧
    101/100000 < D ∧ D < 104/100000 :=
  ⟨_,slope_statistic,PrintedSlope.printed_slope⟩

/-- info: 'PaperLower.leftDerivative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leftDerivative_unique
/-- info: 'PaperLower.counts_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counts_converge
/-- info: 'PaperLower.slope_statistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slope_statistic
/-- info: 'PaperLower.eq_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_slope
/-- info: 'PaperLower.slope_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slope_range

end
end PaperLower

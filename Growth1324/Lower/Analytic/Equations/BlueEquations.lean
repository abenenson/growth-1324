module

public import Growth1324.Lower.Analytic.Equations.RedOrder
public import Growth1324.Lower.Analytic.Equations.RedEquations
public import Growth1324.Lower.Analytic.Equations.InternalSources

/-! # Last-blue equations for ordinary and marked shuffles

`Regular.blue` gives the six unmarked equations. `Regular.marked_blue`
also counts the signed source of the inserted tree with its entire
child list. No infinite input functional is needed.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Checker.Direct.Cuts
noncomputable section

variable {s x t w : ℝ} {T Y : ℝ → ℝ} {G L : Obs}
variable {P Q : Forest → Forest → ℝ} {A B : Six}

structure JoinedSix (s t : ℝ) (P : Forest → Forest → ℝ) (A : Six) : Prop where
  empty : HasSum (joined t P (onJoin (iso nil))) A.empty
  single : HasSum (joined t P (onJoin (iso leaf))) A.single
  val : HasSum (joined t P (onJoin (chosen.marker s))) A.val
  l : HasSum (joined t P (onJoin (chosen.strip s leaf))) A.l
  tree : HasSum (joined t P (onJoin (chosen.strip s twig))) A.tree
  ll : HasSum (joined t P (onJoin (chosen.strip s two))) A.ll

private theorem join_empty :
    onJoin (iso nil) = outer (iso nil) (iso nil) := by
  funext a b
  exact congrArg Six.empty (chosen.basis_join 0 a b)

private theorem join_single :
    onJoin (iso leaf) = outer (iso nil) (iso leaf) + outer (iso leaf) (iso nil) := by
  funext a b
  exact congrArg Six.single (chosen.basis_join 0 a b)

private theorem join_val (s : ℝ) :
    onJoin (chosen.marker s) = outer (chosen.marker s) (chosen.marker s) := by
  funext a b
  exact congrArg Six.val (chosen.basis_join s a b)

private theorem join_l (s : ℝ) :
    onJoin (chosen.strip s leaf) = outer (chosen.strip s leaf) (iso nil) +
      outer (chosen.marker s) (chosen.strip s leaf) := by
  funext a b
  exact congrArg Six.l (chosen.basis_join s a b)

private theorem join_tree (s : ℝ) :
    onJoin (chosen.strip s twig) = outer (chosen.strip s twig) (iso nil) +
      outer (chosen.marker s) (chosen.strip s twig) := by
  funext a b
  exact congrArg Six.tree (chosen.basis_join s a b)

private theorem join_ll (s : ℝ) :
    onJoin (chosen.strip s two) = outer (chosen.strip s two) (iso nil) +
      outer (chosen.strip s leaf) (iso leaf) + outer (chosen.marker s) (chosen.strip s two) := by
  funext a b
  exact congrArg Six.ll (chosen.basis_join s a b)
/-- On the regular interior for `0 ≤ s ≤ x`, the joined sums for two weights of at most linear growth are the concatenation of their all-shuffle and last-blue vectors. -/
theorem Regular.product (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w) (hs : 0 ≤ s)
    (le : s ≤ x) (hg : LinearWeight G) (hl : LinearWeight L) :
    JoinedSix s (T x) (outer G L)
      ((six allCount G s (T x)).cat (six blueCount L s (T x))) := by
  have a0 := h.raw_sum hx le_rfl hg (small_iso hx.1.le nil)
  have a1 := h.raw_sum hx le_rfl hg (small_iso hx.1.le leaf)
  have a2 := h.raw_sum hx le_rfl hg (small_marker hs le)
  have a3 := h.raw_sum hx le_rfl hg (small_strip hs le leaf)
  have a4 := h.raw_sum hx le_rfl hg (small_strip hs le twig)
  have a5 := h.raw_sum hx le_rfl hg (small_strip hs le two)
  have b0 := h.raw_sum hx blue_sub hl (small_iso hx.1.le nil)
  have b1 := h.raw_sum hx blue_sub hl (small_iso hx.1.le leaf)
  have b2 := h.raw_sum hx blue_sub hl (small_marker hs le)
  have b3 := h.raw_sum hx blue_sub hl (small_strip hs le leaf)
  have b4 := h.raw_sum hx blue_sub hl (small_strip hs le twig)
  have b5 := h.raw_sum hx blue_sub hl (small_strip hs le two)
  constructor
  · rw [join_empty]
    exact joined_product a0 b0
  · rw [join_single]
    exact joined_right (joined_product a0 b1) (joined_product a1 b0)
  · rw [join_val]
    exact joined_product a2 b2
  · rw [join_l]
    exact joined_right (joined_product a3 b0) (joined_product a2 b3)
  · rw [join_tree]
    exact joined_right (joined_product a4 b0) (joined_product a2 b4)
  · rw [join_ll]
    exact joined_right (joined_right (joined_product a5 b0) (joined_product a3 b1)) (joined_product a2 b5)

def Six.plus (A B : Six) : Six :=
  ⟨A.empty + B.empty, A.single + B.single, A.val + B.val, A.l + B.l,
    A.tree + B.tree, A.ll + B.ll⟩

theorem JoinedSix.add (a : JoinedSix s t P A) (b : JoinedSix s t Q B) :
    JoinedSix s t (P+Q) (A.plus B) := by
  exact ⟨joined_left a.empty b.empty, joined_left a.single b.single,
    joined_left a.val b.val, joined_left a.l b.l, joined_left a.tree b.tree,
    joined_left a.ll b.ll⟩

def Six.withStart (c t : ℝ) (A : Six) : Six :=
  ⟨c + t*A.empty, t*A.single, c + t*A.val, t*A.l, t*A.tree, t*A.ll⟩

theorem JoinedSix.finish (h : JoinedSix s t (fromList G) A) :
    six blueCount G s t = A.withStart (G nil) t := by
  simp only [six, initial, Six.withStart]
  rw [total_of_raw (joined_sum h.empty),
    total_of_raw (joined_sum h.single),
    total_of_raw (joined_sum h.val),
    total_of_raw (joined_sum h.l),
    total_of_raw (joined_sum h.tree),
    total_of_raw (joined_sum h.ll)]
  simp [iso, marker, strip, leaf]

theorem weight_blue : LinearWeight chosen.blue := by
  refine ⟨1, zero_le_one, fun p ↦ ?_⟩
  rw [blue, abs_of_pos (positive _), one_mul]
  exact (price_range _).2.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem Regular.blue (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w) (hs : 0 ≤ s)
    (le : s ≤ x) :
    six blueCount (fun _ ↦ 1) s (T x) =
      Six.withStart 1 (T x) ((six allCount (fun _ ↦ 1) s (T x)).cat
        (six blueCount chosen.blue s (T x))) := by
  have e : fromList (fun _ ↦ 1) = outer (fun _ ↦ 1) chosen.blue := by
    funext a b
    simp [fromList, outer]
  apply JoinedSix.finish
  rw [e]
  exact h.product hx hs le weight_one weight_blue

variable {m : Menu} (t₀ : Frozen m) (b : ℝ)

/-- The inserted root and every mark strictly below it. -/
def inserted (c : Forest) := chosen.blue c * mark t₀ b (node c nil)

theorem inserted_weight : LinearWeight (inserted t₀ b) := by
  obtain ⟨K, hk, e⟩ := mark_bound t₀ b
  refine ⟨K,hk,fun p ↦ ?_⟩
  have a := e (node p.1 nil,p.2)
  have l : size (node p.1 nil,p.2) = size p + 1 := by
    simp only [size, nodes]
    omega
  rw [l, Nat.cast_add, Nat.cast_one] at a
  rw [inserted, abs_mul, blue, abs_of_pos (positive _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (price_range _).2).trans a

theorem inserted_split :
    fromList (mark t₀ b) = outer (mark t₀ b) chosen.blue +
      outer (fun _ ↦ 1) (inserted t₀ b) := by
  funext a c
  simp only [fromList, mark_append, Pi.add_apply, outer, inserted]
  ring

theorem Regular.marked_blue (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w) (hs : 0 ≤ s)
    (le : s ≤ x) :
    six blueCount (mark t₀ b) s (T x) = Six.withStart 0 (T x)
      (((six allCount (mark t₀ b) s (T x)).cat (six blueCount chosen.blue s (T x))).plus
        ((six allCount (fun _ ↦ 1) s (T x)).cat (six blueCount (inserted t₀ b) s (T x)))) := by
  apply JoinedSix.finish
  rw [inserted_split]
  exact (h.product hx hs le (weight_mark t₀ b) weight_blue).add
    (h.product hx hs le weight_one (inserted_weight t₀ b))

/-- The marked last-blue expression before red cancellation. -/
def lastBlue (s t : ℝ) := Six.withStart 0 t
  (((six allCount (mark t₀ b) s t).cat (six blueCount chosen.blue s t)).plus
    ((six allCount (fun _ ↦ 1) s t).cat (six blueCount (inserted t₀ b) s t)))

def response (t : ℝ) :=
  chosen.J (p t) t (lastBlue t₀ b (p t) t) / chosen.cs (p t) t
/-- On the regular interior with `T x ≤ 1/5` and `p (T x) ≤ x`, the signed marked sum equals the response at the red root. -/
theorem Regular.response_pair (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hu : T x ≤ 1/5) (hp : p (T x) ≤ x) :
    HasSum (fun q ↦ T x ^ size q * reference q * mark t₀ b q.1) (response t₀ b (T x)) := by
  have ht := (h.interior x hx).2.2.1
  have hs := (p_bounds ht hu).1
  have e := h.cancel_pair (weight_mark t₀ b) hx hs hp (small_zero ht hu)
  rw [atRed, h.marked_blue t₀ b hx hs.le hp] at e
  exact e
-- At a positive flat endpoint with the size, root, rate and baseline bounds below, a positive left derivative of a response extension rules out `t₀.Small z`.
open Filter Topology in
theorem Regular.heavy_response (h : Regular T Y w) (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Set.Iio w) w) (hu : T w ≤ 1/5) (hp : p (T w) < w)
    {z D : ℝ} (hz : 0 < z) (hb : b < t₀.baseline z (T w)) (J : ℝ → ℝ)
    (eval : ∀ᶠ x in 𝓝[<] w, J x = response t₀ b (T x))
    (der : HasDerivWithinAt J D (Set.Iio w) w) (pos : 0 < D) : ¬ t₀.Small z := by
  obtain ⟨a, ha⟩ := exists_between hw
  have ct := ht.continuousWithinAt
  have tp := (h.interior a ha).2.2.1.trans (h.upper ct ha)
  have l := ((small_cont tp hu).tendsto.comp ct.tendsto).eventually_lt
    (tendsto_id.mono_left nhdsWithin_le_nhds) hp
  refine h.heavy_of_slope hw ht t₀ hz hb J ?_ der pos
  filter_upwards [l, eval, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with x hx ex lx ax
  have xu := (h.upper ct ⟨ax,lx⟩).le.trans hu
  exact ex.trans (h.response_pair t₀ b ⟨ax,lx⟩ xu hx.le).tsum_eq.symm

/-- Dropping the marks inside the inserted tree already changes the
source on a two-vertex child tree, even at zero baseline offset. -/
theorem internal_required :
    inserted t₀ 0 twig ≠ chosen.blue twig * toll t₀ 0 twig := by
  have l : Real.log chosen.y < 0 :=
    Real.log_neg (by norm_num [Weights.y, chosen]) (by norm_num [Weights.y, chosen])
  have a : 0 < chosen.blue twig := positive _
  have k : mark t₀ 0 nil = 0 := rfl
  intro e
  have h := mul_left_cancel₀ a.ne' e
  change toll t₀ 0 twig + mark t₀ 0 twig + mark t₀ 0 nil = toll t₀ 0 twig at h
  rw [mark_twig, k] at h
  linarith

end
end Domino.Motif.Eight

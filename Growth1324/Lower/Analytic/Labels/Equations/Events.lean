module

public import Growth1324.Lower.Analytic.Labels.Equations.SiblingPart

/-! # From exact and censored events to the signed response slope -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset Checker.Direct.Cuts

variable {T Y : ℝ → ℝ} {x s w D : ℝ} {G : Obs} {N : Forest → Forest → ℕ}

theorem cut_nodes (a : Forest) : cutCount a ≤ nodes a + (1 : ℝ) := by
  induction a with
  | nil => simp [nodes,cutCount,splits]
  | node c a _ ih =>
    rw [cutCount_node,nodes]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (nodes c)]

theorem cut_weight (h : ∀ a, G a ∈ Icc 0 (cutCount a)) : LinearWeight G := by
  refine ⟨1,zero_le_one,fun p ↦ ?_⟩
  rw [abs_of_nonneg (h _).1,one_mul]
  refine ((h _).2.trans (cut_nodes _)).trans ?_
  unfold size
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (nodes p.2)]

theorem LinearWeight.blue (h : LinearWeight G) :
    LinearWeight (fun a ↦ chosen.blue a * G a) := by
  obtain ⟨K,hk,u⟩ := h
  refine ⟨K,hk,fun p ↦ ?_⟩
  change |chosen.blue p.1 * G p.1| ≤ _
  rw [Weights.blue,abs_mul,abs_of_pos (positive _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (price_range _).2).trans (u p)

def packedTerm (N : Forest → Forest → ℕ) (G : Obs) (s t : ℝ) (p : Pair) :=
  (raw N t p * G p.1) • pack (chosen.basis s p.2)

theorem Regular.packed_sum (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (hn : N ≤ allCount) (hg : LinearWeight G) :
    HasSum (packedTerm N G s (T x)) (pack (six N G s (T x))) := by
  have a := h.raw_sum hx hn hg (small_iso hx.1.le nil)
  have l := h.raw_sum hx hn hg (small_iso hx.1.le leaf)
  have v := h.raw_sum hx hn hg (small_marker hs le)
  have r (c : Forest) := h.raw_sum hx hn hg (small_strip hs le c)
  exact (a.prodMk (l.prodMk v)).prodMk ((r leaf).prodMk ((r twig).prodMk (r two)))

abbrev Events := Bool → Forest → ℕ → Packed

def atParent (c : Bool) (u : Forest) (d : ℕ) (a : Forest) :=
  chosen.blue a * vEvent c u d a

def parentValues (s t : ℝ) : Events :=
  fun c u d ↦ pack (six blueCount (atParent c u d) s t)

variable {m : Menu} (f : Frozen m)

def mix (V : Events) : Packed :=
  ∑ d ∈ range 5, ∑ u ∈ (f.rates d).support,
    ((f.rates d).toll u • V true u d + (f.rates d).adjust u • V false u d)
/-- On the regular interior for `0 ≤ s ≤ x`, the sibling contribution is the finite signed combination of exact and promoted parent values. -/
theorem Regular.sibling_mix (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (hs : 0 ≤ s) (le : s ≤ x) :
    siblingPart f s (T x) = mix f (parentValues s (T x)) := by
  have p (c : Bool) (u : Forest) (d : ℕ) :
      HasSum (packedTerm blueCount (atParent c u d) s (T x)) (parentValues s (T x) c u d) :=
    h.packed_sum hx hs le blue_sub (cut_weight (v_range c u d)).blue
  apply (h.packed_sum hx hs le blue_sub (sibling_bound f)).unique
  apply (hasSum_sum (s := range 5) fun d _ ↦ hasSum_sum (s := (f.rates d).support) fun u _ ↦
    ((p true u d).const_smul ((f.rates d).toll u)).add
      ((p false u d).const_smul ((f.rates d).adjust u))).congr_fun
  intro z
  simp only [packedTerm,siblingCost,atParent,root_sources,atDepth,Rates.signed,mul_sum,sum_smul]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun u _ ↦ ?_
  simp only [mul_add,add_smul,smul_smul]
  ring_nf

def Listed (d : ℕ) (u : Forest) :=
  d ∈ range 5 ∧ u ∈ (f.rates d).support

theorem mix_slope {P : ℝ → Events} {V : Events}
    (hp : ∀ d u, Listed f d u → ∀ c,
      HasDerivWithinAt (fun x ↦ P x c u d) (V c u d) (Iio w) w) :
    HasDerivWithinAt (fun x ↦ mix f (P x)) (mix f V) (Iio w) w := by
  exact HasDerivWithinAt.fun_sum fun d hd ↦ HasDerivWithinAt.fun_sum fun u hu ↦
    ((hp d u ⟨hd,hu⟩ true).const_smul ((f.rates d).toll u)).add
      ((hp d u ⟨hd,hu⟩ false).const_smul ((f.rates d).adjust u))

theorem mix_eval {P : ℝ → Events}
    (hp : ∀ d u, Listed f d u → ∀ c,
      ∀ᶠ x in 𝓝[<] w, P x c u d = parentValues x (T x) c u d) :
    ∀ᶠ x in 𝓝[<] w, mix f (P x) = mix f (parentValues x (T x)) := by
  have h : ∀ᶠ x in 𝓝[<] w, ∀ d ∈ range 5, ∀ u ∈ (f.rates d).support,
      ∀ c, P x c u d = parentValues x (T x) c u d := by
    refine (eventually_all_finset _).mpr fun d hd ↦ (eventually_all_finset _).mpr fun u hu ↦ ?_
    exact eventually_all.mpr (hp d u ⟨hd,hu⟩)
  filter_upwards [h] with x hx
  refine sum_congr rfl fun d hd ↦ sum_congr rfl fun u hu ↦ ?_
  rw [hx d hd u hu true,hx d hd u hu false]

/-- The finite signed test for the actual depth and sibling events.
Only labels listed at that depth are required. -/
theorem Turn.heavy_events (h : Turn T Y w D) {b z : ℝ} (hz : 0 < z)
    (hb : b < f.baseline z (T w)) {P : ℝ → Events} {V : Events}
    (eval : ∀ d u, Listed f d u → ∀ c,
      ∀ᶠ x in 𝓝[<] w, P x c u d = parentValues x (T x) c u d)
    (dp : ∀ d u, Listed f d u → ∀ c,
      HasDerivWithinAt (fun x ↦ P x c u d) (V c u d) (Iio w) w)
    (pos : 0 < responseSlope w (T w) (Y w) D
      (mix f (P w) + knownPart f b (w,T w,Y w)) (mix f V + knownSlope f b w (T w) (Y w) D)) :
    ¬ f.Small z := by
  refine h.heavy_sibling f b hz hb ?_ (mix_slope f dp) pos
  filter_upwards [mix_eval f eval,h.near] with x e a
  exact e.trans (h.regular.sibling_mix f a.1 a.1.1.le le_rfl).symm

end
end Domino.Motif.Eight

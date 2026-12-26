module

public import Growth1324.Lower.Analytic.Labels.Equations.Divisors

/-! # Initial states for the exact sibling equations -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {T Y : ℝ → ℝ} {w s x : ℝ}

def gate (d : ℕ) (a : Forest) : ℝ := if d ≤ lastDepth a then 1 else 0

theorem gate_zero : gate 0 = fun _ ↦ 1 := by
  funext a
  simp [gate]

theorem last_gate (d : ℕ) (a c : Forest) :
    labelObs (some d) false nil (grow a c) = gate d c := by
  simp only [labelObs]
  induction a with
  | nil => simp [vEvent,uEvent,Rates.exactMark,gate,grow,Forest.join,Forest.mirror]
  | node u a _ ih =>
    have h : grow (node u a) c = node u (grow a c) := rfl
    rw [h,vEvent,ih]
    simp [uEvent,Rates.exactMark,grow_mirror]

theorem gate_step (d : ℕ) : gate (d+1) = labelObs (some d) false nil := by
  funext f
  by_cases e : f = nil
  · subst f
    simp [gate,lastDepth,firstDepth,Forest.mirror,labelObs,vEvent]
  obtain ⟨a,c,rfl⟩ := as_grow f e
  rw [last_gate]
  simp [gate,lastDepth,grow_mirror,firstDepth]
  rfl

def beginning (d : ℕ) (s t : ℝ) (A : Six) :=
  (A.cat (lastLocal (lastPrices (gate d)) s t)).plus
    (wholeLocal (wholePrices (labelObs (some d) false nil)) s t)
/-- Under the bounds below, the empty exact label at depth `d` has parent vector `chosen.x` times its last-blue vector plus `T x` times `beginning`. -/
theorem Regular.initial_parent (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5) (d : ℕ) :
    stateK (some d) false nil s (T x) =
      ((stateW (some d) false nil s (T x)).scale chosen.x).plus
        ((beginning d s (T x) (six allCount (fun _ ↦ 1) s (T x))).scale (T x)) := by
  have e : extraTest (labelObs (some d) false nil) =
      outer (fun _ ↦ 1) (lastObs (lastPrices (gate d))) +
      wholeObs (wholePrices (labelObs (some d) false nil)) := by
    funext a c
    simp only [extraTest,Pi.add_apply,whole_probe,outer,last_probe,last_gate]
    ring
  refine h.priced_split hx hs.le le (label_weight _ _ _) rfl ?_
  rw [e]
  exact (h.last_test hx hs le sm hi weight_one _).add (h.whole_test hx hs le sm hi _)
/-- For `0 ≤ s ≤ x` on the regular interior, the empty exact label at depth `d` uses the unrestricted prefix and the priced `gate d` for the last blue tree. -/
theorem Regular.initial_state (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 ≤ s) (le : s ≤ x) (d : ℕ) :
    stateW (some d) false nil s (T x) = Six.withStart 0 (T x)
      ((six allCount (fun _ ↦ 1) s (T x)).cat (six blueCount (priced (gate d)) s (T x))) := by
  have e : fromList (labelObs (some d) false nil) = outer (fun _ ↦ 1) (priced (gate d)) := by
    funext a c
    simp only [fromList,last_gate,outer,priced,one_mul]
  have g : LinearWeight (gate d) := by
    cases d with
    | zero => rw [gate_zero]; exact weight_one
    | succ n => rw [gate_step]; exact label_weight _ _ _
  apply JoinedSix.finish
  rw [e]
  exact h.product hx hs le weight_one g.blue

def anchored (k : Option ℕ) (c : Bool) (u : Forest) (t : ℝ) :=
  ∑' p, t ^ size p * reference p * labelObs k c u p.1

theorem Regular.anchor_eq (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (k : Option ℕ)
    (c : Bool) (u : Forest) :
    total allCount (labelObs k c u) (T x) (chosen.marker 0) = anchored k c u (T x) := by
  have l := h.total_pair (label_weight k c u) hx (small_marker le_rfl hx.1.le)
  simp only [marker_zero,mul_one] at l
  exact l.tsum_eq.symm
/-- At a turn, each zero-marker label sum along the branch has left derivative zero. -/
theorem Turn.flat_anchor {D : ℝ} (h : Turn T Y w D) (k : Option ℕ) (c : Bool) (u : Forest) :
    HasDerivWithinAt (fun x ↦ anchored k c u (T x)) 0 (Iio w) w := by
  apply h.flat_roots (M := labelObs k c u)
  cases k with
  | none =>
    exact fun a ↦ ⟨(u_range c u a).1,(u_range c u a).2.trans (cutCount_one a)⟩
  | some d => exact v_range c u d

theorem redDiv_ne {s t : ℝ} (ht : 0 < t) (hi : t ≤ 1/5) (hp : p t < s) (sm : s ≤ 1) :
    redDiv t s ≠ 0 := by
  intro e
  have k := factor ht.le hi ((p_bounds ht hi).1.trans hp).ne'
  rw [show chosen.H s t - chosen.cs s t = 0 from e,mul_zero,zero_mul] at k
  exact (mul_pos (sub_pos.mpr hp) (k_bound ht.le hi sm)).ne k

/-- Reconstruct the red completion from a blue vector and its anchor. -/
def reroot (s t b : ℝ) (W : Six) :=
  restore t ((chosen.J s t W - chosen.cs s t*b) / redDiv t s) W

theorem Regular.reroot (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (hs : 0 < s)
    (le : s ≤ x) (nz : redDiv (T x) s ≠ 0) (k : Option ℕ) (c : Bool) (u : Forest) :
    stateA k c u s (T x) = Eight.reroot s (T x) (anchored k c u (T x))
      (stateW k c u s (T x)) := by
  have r := h.red (label_weight k c u) hx hs le
  unfold redDiv at nz
  rw [← h.anchor_eq hx,Eight.reroot,stateW,← r.value,redDiv,mul_div_cancel_left₀ _ nz]
  exact r.restore_eq

/-- Away from a site the transfer is solved by ordinary division. -/
def away (m : Block) (s b : ℝ) (B : Six) :=
  m.solve B (m.rhs s B b / m.divisor s)

theorem Regular.away (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hi : T x < 1/5)
    (k : Option ℕ) (a c : Forest) (p : (siteBlock k (T x) s).Pivots)
    (nz : siteDiv k (T x) s ≠ 0) :
    stateW k true (node c a) s (T x) = Eight.away (siteBlock k (T x) s) s
      (anchored k true (node c a) (T x)) (sourceVector k a c s (T x)) := by
  have g := h.transfer_eq hx hs le sm hi k a c
  have r := h.red (label_weight k true (node c a)) hx hs le
  rw [h.anchor_eq hx] at r
  have e := (siteBlock k (T x) s).residual p r g
  unfold siteDiv at nz
  rw [Eight.away,e,mul_div_cancel_left₀ _ nz]
  exact (siteBlock k (T x) s).recover p r g

end
end Domino.Motif.Eight

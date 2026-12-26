module

public import Growth1324.Lower.Markers.Divisors.InteriorResidual

/-! # The weighted promoted state sum at an arbitrary marker -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Filter Topology Set Checker.Direct.Cuts
noncomputable section

variable {m : Menu} (f : Frozen m)

namespace SignedToll

theorem slot_base (d : ℕ) : (f.rates d).T nil = f.base := by
  change f.rate true (m.label nil) d = _
  rw [m.exact_label m.empty,f.virtual]

theorem slot_nil (d : ℕ) : (f.rates d).ceiling nil = f.base := by
  rw [(f.rates d).ceiling_eq nil (f.rates d).empty,slot_base]

/-- Individual tolls are signed. Their censored sum telescopes. -/
theorem slot_telescope (d : ℕ) (a : Forest) :
    (∑ u ∈ (f.rates d).support, (f.rates d).toll u * Rates.censored u a) =
      Real.log ((f.rates d).ceiling a) - Real.log f.base := by
  have z : (f.rates d).toll nil * Rates.censored nil a = 0 := by
    rw [censor_nil,mul_zero]
  have e := (f.rates d).telescope a
  rw [slot_base] at e
  have k := Finset.sum_erase_add (f.rates d).labels
    (fun u ↦ (f.rates d).toll u * Rates.censored u a) (f.rates d).empty
  rw [z,add_zero] at k
  rw [Rates.support,k,← Finset.sum_coe_sort]
  linarith only [e]

theorem slot_ge (d : ℕ) (a : Forest) : f.base ≤ (f.rates d).ceiling a := by
  rw [f.ceiling]
  exact f.above _ _ (m.label_spec a).1 d

/-- This covers slot 0. `Frozen.falling` does not. -/
theorem slot_le {d : ℕ} (hd : d ≤ 4) (a : Forest) :
    (f.rates d).ceiling a ≤ f.cap nil d := by
  rw [f.ceiling]
  have q := (m.label_spec a).1
  exact (f.bounded true _ q d hd).2.1.trans (f.extend (Promotes.empty _) q hd).2.2.1

def atSlot (d : ℕ) (a : Forest) : ℝ :=
  ∑ u ∈ (f.rates d).support, (f.rates d).toll u * vEvent true u d a

theorem atDepth_split (d : ℕ) (a : Forest) :
    atDepth f d a = atSlot f d a +
      ∑ u ∈ (f.rates d).support, (f.rates d).adjust u * vEvent false u d a := by
  simp only [atDepth,Rates.signed,atSlot,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem atSlot_nil (d : ℕ) : atSlot f d nil = 0 := by simp [atSlot,vEvent]

theorem atSlot_node (d : ℕ) (c a : Forest) :
    atSlot f d (node c a) =
      (if d ≤ lastDepth c then
        Real.log ((f.rates d).ceiling a.mirror) - Real.log f.base else 0) + atSlot f d a := by
  have e := slot_telescope f d a.mirror
  rw [← e]
  by_cases g : d ≤ lastDepth c
  · simp only [atSlot,vEvent,uEvent,g,ite_true,mul_add,Finset.sum_add_distrib]
  · simp only [atSlot,vEvent,g,ite_false,zero_add]

/-- At slot 0 every root passes the depth test. -/
theorem atSlot_zero (c a : Forest) :
    atSlot f 0 (node c a) =
      (Real.log ((f.rates 0).ceiling a.mirror) - Real.log f.base) + atSlot f 0 a := by
  rw [atSlot_node,ite_eq_left (Nat.zero_le _)]

/-- The singleton contributes nothing at any slot. -/
theorem atSlot_leaf (d : ℕ) : atSlot f d leaf = 0 := by
  rw [leaf,atSlot_node,atSlot_nil,show (nil : Forest).mirror = nil from rfl,slot_nil,
    sub_self,ite_self,zero_add]

/-- The first possible nonzero response: two leaves, at slot 0 only. -/
theorem atSlot_zero_two :
    atSlot f 0 two = Real.log (f.rate true leaf 0) - Real.log f.base := by
  rw [two,atSlot_zero,atSlot_leaf,add_zero,
    show leaf.mirror = leaf by simp [leaf,Forest.mirror,Forest.join],f.ceiling,
    m.exact_label (show leaf ∈ m.labels from m.singleton)]

theorem atSlot_succ_two (d : ℕ) : atSlot f (d+1) two = 0 := by
  rw [two,atSlot_node,atSlot_leaf,add_zero,ite_eq_right]
  simp [lastDepth,firstDepth,Forest.mirror]

theorem atSlot_nonneg (d : ℕ) (a : Forest) : 0 ≤ atSlot f d a := by
  induction a with
  | nil => exact (atSlot_nil f d).ge
  | node c a _ ih =>
    rw [atSlot_node]
    refine add_nonneg ?_ ih
    split
    · exact sub_nonneg.mpr (Real.log_le_log f.positive (slot_ge f d _))
    · exact le_rfl

def slotCap (d : ℕ) : ℝ := Real.log (f.cap nil d) - Real.log f.base

/-- `cutCount - 1` is the number of roots, so nil gives equality at zero. -/
theorem atSlot_le {d : ℕ} (hd : d ≤ 4) (a : Forest) :
    atSlot f d a ≤ (cutCount a - 1) * slotCap f d := by
  have up (b : Forest) :
      Real.log ((f.rates d).ceiling b) - Real.log f.base ≤ slotCap f d :=
    sub_le_sub_right (Real.log_le_log ((f.rates d).ceiling_pos b) (slot_le f hd b)) _
  have nn : 0 ≤ slotCap f d :=
    (sub_nonneg.mpr (Real.log_le_log f.positive (slot_ge f d nil))).trans (up nil)
  induction a with
  | nil => rw [atSlot_nil,cut_start,sub_self,zero_mul]
  | node c a _ ih =>
    rw [atSlot_node,cutCount_node]
    have g : (if d ≤ lastDepth c then
        Real.log ((f.rates d).ceiling a.mirror) - Real.log f.base else 0) ≤ slotCap f d := by
      split
      · exact up _
      · exact nn
    linarith only [g,ih]

def tollObs (a : Forest) : ℝ := ∑ d ∈ Finset.range 5, atSlot f d a

theorem tollObs_nonneg (a : Forest) : 0 ≤ tollObs f a :=
  Finset.sum_nonneg fun d _ ↦ atSlot_nonneg f d a

theorem tollObs_nil : tollObs f nil = 0 := by simp [tollObs,atSlot_nil]
theorem tollObs_leaf : tollObs f leaf = 0 := by simp [tollObs,atSlot_leaf]

theorem tollObs_two :
    tollObs f two = Real.log (f.rate true leaf 0) - Real.log f.base := by
  rw [tollObs,Finset.sum_range_succ',atSlot_zero_two]
  simp [atSlot_succ_two]

theorem tollObs_le (a : Forest) :
    tollObs f a ≤ (∑ d ∈ Finset.range 5, slotCap f d) * (cutCount a - 1) := by
  rw [tollObs,Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [mul_comm]
  exact atSlot_le f (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) a
theorem slot_zero_twice : atSlot f 0 (node nil two) =
    (Real.log ((f.rates 0).ceiling two.mirror)-Real.log f.base) +
      (Real.log (f.rate true leaf 0)-Real.log f.base) := by
  rw [atSlot_zero,atSlot_zero_two]

end SignedToll

open SignedToll

variable {T Y : ℝ → ℝ} {w D s r t : ℝ}

theorem all_raw_nn (ht : 0 ≤ t) (z : Pair) : 0 ≤ raw allCount t z :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) (mass_pos _).le)
    (mass_pos _).le) (Nat.cast_nonneg _)

theorem Turn.all_val (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Icc 0 w)
    {G : Obs} (hg : ∀ a, |G a| ≤ cutCount a) :
    HasSum (weighed allCount G (chosen.marker s) (T w)) (six allCount G s (T w)).val := by
  have z := (h.endpoint_raw o le_rfl hg (small_marker hs.1 hs.2)).hasSum
  have e := total_of_raw z
  change HasSum _ (total allCount G (T w) (chosen.marker s))
  rw [e]
  exact z

theorem Turn.stateSum_hasSum (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) :
    HasSum (weighed allCount (tollObs f) (chosen.marker s) (T w)) (stateSum f s (T w)) := by
  have z : HasSum (fun q ↦ ∑ d ∈ Finset.range 5, ∑ u ∈ (f.rates d).support,
      (f.rates d).toll u *
        weighed allCount (labelObs (some d) true u) (chosen.marker s) (T w) q)
      (stateSum f s (T w)) :=
    hasSum_sum (s := Finset.range 5) fun d _ ↦ hasSum_sum (s := (f.rates d).support) fun u _ ↦
      (h.all_val o hs (label_bound (some d) true u)).mul_left _
  apply z.congr_fun
  intro q
  simp only [weighed,tollObs,atSlot,labelObs,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- One observable replaces the signed double sum over labels. -/
theorem Turn.stateSum_eq (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) :
    stateSum f s (T w) = (six allCount (tollObs f) s (T w)).val :=
  (total_of_raw (h.stateSum_hasSum f o hs)).symm

theorem Turn.stateSum_nonneg (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) : 0 ≤ stateSum f s (T w) :=
  hasSum_le (fun q ↦ mul_nonneg
      (mul_nonneg (all_raw_nn h.size_pos.le q) (tollObs_nonneg f _))
      (zero_le_one.trans (marker_mono hs.1 le_rfl _).1))
    hasSum_zero (h.stateSum_hasSum f o hs)

theorem Turn.stateSum_mono (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : 0 ≤ s) (le : s ≤ r) (hr : r ≤ w) :
    stateSum f s (T w) ≤ stateSum f r (T w) :=
  hasSum_le (fun q ↦ mul_le_mul_of_nonneg_left (marker_mono hs le _).2
      (mul_nonneg (all_raw_nn h.size_pos.le q) (tollObs_nonneg f _)))
    (h.stateSum_hasSum f o ⟨hs,le.trans hr⟩) (h.stateSum_hasSum f o ⟨hs.trans le,hr⟩)

/-- An independent lower bound from any finite set of pairs. -/
theorem Turn.stateSum_finite (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) (I : Finset Pair) :
    ∑ q ∈ I, weighed allCount (tollObs f) (chosen.marker s) (T w) q ≤ stateSum f s (T w) :=
  sum_le_hasSum I (fun q _ ↦ mul_nonneg
      (mul_nonneg (all_raw_nn h.size_pos.le q) (tollObs_nonneg f _))
      (zero_le_one.trans (marker_mono hs.1 le_rfl _).1))
    (h.stateSum_hasSum f o hs)

/-- An independent upper bound. No promoted anchor occurs on the right. -/
theorem Turn.stateSum_le (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) :
    stateSum f s (T w) ≤ (∑ d ∈ Finset.range 5, slotCap f d) *
      ((six allCount cutCount s (T w)).val - (six allCount (fun _ ↦ 1) s (T w)).val) := by
  have a := h.all_val o hs (G := cutCount) fun b ↦ (abs_of_nonneg (cut_range b).1).le
  have c := h.all_val o hs (G := fun _ ↦ 1) fun b ↦ by rw [abs_one]; exact cutCount_one b
  refine hasSum_le (fun q ↦ ?_) (h.stateSum_hasSum f o hs) ((a.sub c).mul_left _)
  have g := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tollObs_le f q.1) (all_raw_nn h.size_pos.le q))
    (zero_le_one.trans (marker_mono hs.1 (le_refl s) q.2).1)
  simp only [weighed]
  linarith only [g]

theorem Turn.anchor_end (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (i : Option ℕ) (c : Bool) (a : Forest) :
    (stateA i c a 0 (T w)).val = anchored i c a (T w) := by
  have e := (h.leftA o (show (0:ℝ) ∈ Icc 0 w from ⟨le_rfl,h.pos.le⟩) i c a).val.tendsto
  have g := (h.flat_anchor i c a).continuousWithinAt.tendsto
  refine tendsto_nhds_unique e (g.congr' ?_)
  filter_upwards [h.near] with x hx
  exact (h.regular.anchor_eq hx.1 i c a).symm

theorem Turn.stateSum_zero (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    stateSum f 0 (T w) = betaV f (T w) :=
  toll_congr f fun d a _ ↦ h.anchor_end o (some d) true a

theorem Turn.betaV_nonneg (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    0 ≤ betaV f (T w) := by
  rw [← h.stateSum_zero f o]
  exact h.stateSum_nonneg f o ⟨le_rfl,h.pos.le⟩

theorem Turn.betaV_le_state (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) : betaV f (T w) ≤ stateSum f s (T w) := by
  rw [← h.stateSum_zero f o]
  exact h.stateSum_mono f o le_rfl hs.1 hs.2

end
end Domino.Motif.Eight

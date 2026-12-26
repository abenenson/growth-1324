module

public import Growth1324.Lower.Finite.Copies.Gaps.DeletedGaps
public import Growth1324.Lower.Finite.Blocks.RepresentativePrices

/-! # The factor earned along a path of single gap deletions

Delete one interior gap at a time from the code being served. Each step earns
the connector value `C`, or `1/(2-C)` when the next gap of the code at hand
reaches the deleted gap, so its width is at least one there. The factor of a
path is the product of the factors read at the codes actually met.

The inequality for one step is not proved here. It is the hypothesis
`StepGain`, stated in full and named in every theorem that uses it. All
statements without that hypothesis hold outright.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Copy
open Forest Finset Jump
noncomputable section

/-- The gaps left when gap `k` is deleted. -/
def skip (k j : ℕ) : ℕ := if j < k then j else j+1

theorem skip_strict (k : ℕ) : StrictMono (skip k) := by
  intro a b h
  unfold skip
  split <;> split <;> omega

/-- `c` is `p` without the interior gap `k`. Gap zero and the last gap stay,
and no barrier of `c` is looser than the one it comes from. -/
structure Deletes (k : ℕ) (c p : Code) : Prop where
  first : 0 < k
  inner : k < p.length
  len : c.length + 1 = p.length
  embeds : Embeds (skip k) c p

variable {k g : ℕ} {r f e : ℝ} {a c m p q u v : Code}

namespace Deletes

theorem lift (h : Deletes k c p) : Lift c p := ⟨skip k,ite_eq_left h.first,h.embeds⟩

/-- Both ends of the served interval stay in place. -/
theorem ends (h : Deletes k c p) : skip k 0 = 0 ∧ skip k c.length = p.length := by
  have := h.first
  have := h.inner
  have := h.len
  constructor <;> unfold skip <;> split <;> omega

theorem nonempty (h : Deletes k c p) : c ≠ [] := by
  have := h.first
  have := h.inner
  have := h.len
  exact List.length_pos_iff.mp (by omega)

end Deletes

/-! ### The two factors -/

/-- The connector value `C`, the weighted count of all forests on one gap. -/
def low (r : ℝ) : ℝ := r / unit

/-- The full step `1/(2-C)`. -/
def high (r : ℝ) : ℝ := 1 / (2 - low r)

/-- The factor for deleting gap `k` from `p`. The width is read in `p`, the
code that still has the gap. -/
def gain (r : ℝ) (k : ℕ) (p : Code) : ℝ := if 1 ≤ width p (k+1) then high r else low r

theorem gain_high (h : 1 ≤ width p (k+1)) : gain r k p = high r := ite_eq_left h

theorem gain_low (h : width p (k+1) = 0) : gain r k p = low r :=
  ite_eq_right (by omega)

/-- At a small root, `low` is the weighted forest sum with both codes empty. -/
theorem joint_empty (hr : SmallRoot g r) : joint (rate g) [] [] = low r := by
  rw [joint,(joint_sum hr whole_nil.1 whole_nil).tsum_eq,(Values.solves g r).init]
  rfl

theorem one_lt_low (hr : SmallRoot g r) : 1 < low r := by
  have hg : (0:ℝ) < g := by linarith [hr.pos,hr.small]
  have h : 0 < r*r/g := div_pos (mul_pos hr.pos hr.pos) hg
  rw [low,one_lt_div unit_pos]
  linarith [hr.eqn]

theorem low_lt_two (hr : SmallRoot g r) : low r < 2 := by
  have hg : (0:ℝ) < g := by linarith [hr.pos,hr.small]
  have h : r*r/g < r/2 := by
    rw [div_lt_div_iff₀ hg two_pos]
    nlinarith [mul_pos hr.pos (sub_pos.mpr hr.small)]
  rw [low,div_lt_iff₀ unit_pos]
  linarith [hr.eqn]

theorem low_lt_high (hr : SmallRoot g r) : low r < high r := by
  have h := low_lt_two hr
  have h' := one_lt_low hr
  rw [high,lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr h')]

theorem one_le_gain (hr : SmallRoot g r) (k : ℕ) (p : Code) : 1 ≤ gain r k p := by
  have h := one_lt_low hr
  have h' := low_lt_high hr
  unfold gain
  split <;> linarith

/-- **The one step that is assumed.** `c` is `p` without one interior gap, both
are whole, and the partner `q` is any whole code, the empty one included. This
is exactly the inequality for a single deletion with its own factor. It says
nothing about two deletions, a second changed side, budgets or scores. -/
def StepGain (g : ℕ) (r : ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃c p : Code⦄, Deletes k c p → Whole c → Whole p → ∀ ⦃q : Code⦄, Whole q →
    gain r k p * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q

/-- The unscaled comparison needs no `StepGain` assumption. -/
theorem Deletes.paired_le (hr : SmallRoot g r) (h : Deletes k c p) (hc : Whole c)
    (hp : Whole p) (hq : Whole q) :
    paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q :=
  h.lift.paired_le hr (Lift.refl q) hc hp hq hq

/-! ### Paths -/

/-- A path from the source `c` up to the served code, with its factor. A move
that deletes nothing, or that is not to be credited, has factor one. -/
inductive Route (r : ℝ) (c : Code) : Code → ℝ → Prop
  | refl : Route r c c 1
  | loose {m p : Code} {f : ℝ} (prev : Route r c m f) (h : Lift m p) (hp : Whole p) :
      Route r c p f
  | step {m p : Code} {f : ℝ} {k : ℕ} (prev : Route r c m f) (h : Deletes k m p)
      (hp : Whole p) : Route r c p (f * gain r k p)

namespace Route

theorem whole (h : Route r c p f) (hc : Whole c) : Whole p := by
  cases h with
  | refl => exact hc
  | loose _ _ hp => exact hp
  | step _ _ hp => exact hp

/-- Gap zero of the source is gap zero of the served code on every path. -/
theorem lift (h : Route r c p f) : Lift c p := by
  induction h with
  | refl => exact Lift.refl c
  | loose _ h _ ih => exact ih.trans h
  | step _ h _ ih => exact ih.trans h.lift

theorem one_le (hr : SmallRoot g r) (h : Route r c p f) : 1 ≤ f := by
  induction h with
  | refl => exact le_rfl
  | loose _ _ _ ih => exact ih
  | step _ _ _ ih => exact one_le_mul_of_one_le_of_one_le ih (one_le_gain hr _ _)

/-- An empty served code has an empty source, and no factor. -/
theorem nil_right (h : Route r c p f) (empty : p = []) : c = [] ∧ f = 1 := by
  induction h with
  | refl => exact ⟨empty,rfl⟩
  | loose _ h _ ih =>
    subst empty
    exact ih h.nil_right
  | step _ h _ _ =>
    subst empty
    exact absurd h.inner (Nat.not_lt_zero _)

/-- One side moves along its path, against a fixed partner. -/
theorem left_le (hr : SmallRoot g r) (gains : StepGain g r) (h : Route r c p f)
    (hc : Whole c) (hq : Whole q) :
    f * paired (rate g) (den g r) c q ≤ paired (rate g) (den g r) p q := by
  induction h with
  | refl => rw [one_mul]
  | loose prev h hp ih =>
    exact ih.trans (h.paired_le hr (Lift.refl q) (prev.whole hc) hp hq hq)
  | step prev h hp ih =>
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ih (zero_le_one.trans (one_le_gain hr _ _))).trans ?_
    rw [mul_comm]
    exact gains h (prev.whole hc) hp hq

/-- Both sides move, each along its own path. The case `c = u`, `p = v` is the
self-pair of codes. The product `f * e` is a square when the factors coincide. -/
theorem both_le (hr : SmallRoot g r) (gains : StepGain g r) (h : Route r c p f)
    (h' : Route r u v e) (hc : Whole c) (hu : Whole u) :
    f * e * paired (rate g) (den g r) c u ≤ paired (rate g) (den g r) p v := by
  have right := h'.left_le hr gains hu hc
  rw [paired_flip hr u c,paired_flip hr v c] at right
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left right (zero_le_one.trans (h.one_le hr))).trans
    (h.left_le hr gains hc (h'.whole hu))

end Route

/-! ### The code left after a deletion -/

/-- The first gap kept at or after gap `b`, in the new numbering. -/
def back (k b : ℕ) : ℕ := if b ≤ k then b else b-1

/-- Delete gap `k`. Each barrier moves to the first gap kept at or after it. -/
def erase (k : ℕ) (p : Code) : Code :=
  (List.range (p.length-1)).map fun i ↦
    i+1 - back k (skip k (i+1) - width p (skip k (i+1)))

theorem length_erase (k : ℕ) (p : Code) : (erase k p).length = p.length-1 := by simp [erase]

theorem width_erase {j : ℕ} (hj : 0 < j) (hl : j < p.length) :
    width (erase k p) j = j - back k (skip k j - width p (skip k j)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h : i < p.length-1 := by omega
  simp [width,erase,List.getElem?_range h]

theorem code_ext {a b : Code} (len : a.length = b.length)
    (h : ∀ j ≤ a.length, width a j = width b j) : a = b := by
  refine List.ext_getElem len fun i h1 h2 ↦ ?_
  have e := h (i+1) h1
  simpa [width,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] using e

theorem normal_of (h : ∀ j ≤ a.length, width a j ≤ j) : Normal a := by
  have e : part a 0 a.length = clip a 1 := by simp [part]
  rw [Normal,← e]
  refine code_ext (by rw [length_part]; omega) fun j hj ↦ ?_
  rw [length_part] at hj
  rw [width_part _ _ _ _ (by omega),Nat.zero_add,min_eq_left (h j (by omega))]

theorem erase_deletes (first : 0 < k) (inner : k < p.length) : Deletes k (erase k p) p := by
  have len := length_erase k p
  refine ⟨first,inner,by omega,skip_strict k,?_,?_⟩
  · rw [len]
    unfold skip
    split <;> omega
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · simp [skip,first]
    rw [width_erase pos (by omega)]
    generalize width p (skip k j) = w
    unfold back skip
    split_ifs <;> omega

theorem erase_whole (hp : Whole p) (first : 0 < k) (inner : k < p.length) :
    Whole (erase k p) := by
  have len := length_erase k p
  refine ⟨normal_of fun j hj ↦ ?_,?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl|pos
    · exact le_rfl
    rw [width_erase pos (by omega)]
    exact Nat.sub_le _ _
  · rw [len,width_erase (by omega) (by omega)]
    have e : skip k (p.length-1) = p.length := by
      unfold skip
      split <;> omega
    rw [e,hp.2,Nat.sub_self]
    simp [back]

/-- No code left by the deletion is wider. -/
theorem Deletes.wider (h : Deletes k c p) (hc : Whole c) : Wider c (erase k p) := by
  have len := h.len
  have first := h.first
  have inner := h.inner
  refine ⟨by rw [length_erase]; omega,fun j hj ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · exact le_rfl
  have b := h.embeds.barrier j hj
  have w := width_le hc hj
  rw [width_erase pos (by omega)]
  revert b
  generalize skip k j - width p (skip k j) = b
  unfold back skip
  split_ifs <;> omega

/-! ### A finite list of deletions -/

/-- Delete the listed gaps in order. Each number refers to the code at hand. -/
def erases : Code → List ℕ → Code
  | p, [] => p
  | p, k::ks => erases (erase k p) ks

/-- Every listed gap is interior to the code it is deleted from. -/
def inner : Code → List ℕ → Bool
  | _, [] => true
  | p, k::ks => decide (0 < k ∧ k < p.length) && inner (erase k p) ks

/-- The factor of the list, read at the intermediate codes. -/
def product (r : ℝ) : Code → List ℕ → ℝ
  | _, [] => 1
  | p, k::ks => product r (erase k p) ks * gain r k p

/-- The same intermediate codes give the source and the factor. -/
theorem route (r : ℝ) (ks : List ℕ) (hp : Whole p) (ok : inner p ks = true)
    (h : Lift c (erases p ks)) : Route r c p (product r p ks) := by
  induction ks generalizing p with
  | nil => exact .loose .refl h hp
  | cons k ks ih =>
    rw [inner,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .step (ih (erase_whole hp ok.1.1 ok.1.2) ok.2 h) (erase_deletes ok.1.1 ok.1.2) hp

/-! ### Integers rounded down -/

/-- Two integer factors on scale `S`, each at most the real one. -/
structure Floors (r : ℝ) (S lo hi : ℕ) : Prop where
  scale : 0 < S
  low_le : (lo:ℝ) / S ≤ low r
  high_le : (hi:ℝ) / S ≤ high r

/-- The integer tests that place both factors on the safe side. -/
theorem Floors.of_check {S lo hi : ℕ} (hr : SmallRoot g r) (scale : 0 < S)
    (left : g*lo*S ≤ unit*lo*lo + g*S*S) (branch : 2*unit*lo < g*S)
    (top : hi*(2*S-lo) ≤ S*S) (small : lo < 2*S) : Floors r S lo hi := by
  have hu := unit_pos
  have hS : (0:ℝ) < S := by exact_mod_cast scale
  have hg : (0:ℝ) < g := by linarith [hr.pos,hr.small]
  have left' : (g:ℝ)*lo*S ≤ unit*lo*lo + g*S*S := by exact_mod_cast left
  have branch' : 2*(unit:ℝ)*lo < g*S := by exact_mod_cast branch
  have eqn : r*g = unit*g + r*r := by
    have h := hr.eqn
    field_simp at h
    linarith
  have first : (lo:ℝ) / S ≤ low r := by
    rw [low,div_le_div_iff₀ hS hu]
    by_contra! bad
    have sum : lo*(unit:ℝ) + r*S < g*S := by nlinarith [mul_pos hS (sub_pos.mpr hr.small)]
    have h := mul_pos (sub_pos.mpr bad) (sub_pos.mpr sum)
    have h1 := mul_le_mul_of_nonneg_left left' hu.le
    have h2 := congrArg (fun x ↦ x*((S:ℝ)*S)) eqn
    nlinarith
  refine ⟨scale,first,?_⟩
  have two := low_lt_two hr
  have small' : (lo:ℝ) < 2*S := by exact_mod_cast small
  have top' : (hi:ℝ)*(2*S-lo) ≤ S*S := by
    have h : ((hi*(2*S-lo) : ℕ):ℝ) ≤ ((S*S : ℕ):ℝ) := Nat.cast_le.mpr top
    rw [Nat.cast_mul,Nat.cast_sub small.le] at h
    push_cast at h
    exact h
  have e : (hi:ℝ)/S ≤ 1/(2-lo/S) := by
    have pos : 0 < 2 - (lo:ℝ)/S := by
      rw [sub_pos,div_lt_iff₀ hS]
      exact small'
    rw [div_le_div_iff₀ hS pos,one_mul,mul_sub,← mul_div_assoc,sub_le_iff_le_add,
      ← sub_le_iff_le_add',le_div_iff₀ hS]
    linarith
  exact e.trans (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- Multiply by the integer factors along the list, rounding down each time. -/
def floors (S lo hi : ℕ) : ℕ → Code → List ℕ → ℕ
  | x, _, [] => x
  | x, p, k::ks => floors S lo hi (x*(if 1 ≤ width p (k+1) then hi else lo)/S) (erase k p) ks

theorem product_pos (hr : SmallRoot g r) (p : Code) (ks : List ℕ) : 0 < product r p ks := by
  induction ks generalizing p with
  | nil => exact zero_lt_one
  | cons k ks ih => exact mul_pos (ih _) (zero_lt_one.trans_le (one_le_gain hr _ _))

theorem floors_le {S lo hi : ℕ} (hr : SmallRoot g r) (h : Floors r S lo hi) (x : ℕ)
    (p : Code) (ks : List ℕ) :
    (floors S lo hi x p ks : ℝ) / S ≤ x / S * product r p ks := by
  have hS : (0:ℝ) < S := by exact_mod_cast h.scale
  induction ks generalizing x p with
  | nil => simp [floors,product]
  | cons k ks ih =>
    rw [floors,product]
    refine (ih _ _).trans ?_
    have factor : ((if 1 ≤ width p (k+1) then hi else lo : ℕ):ℝ) / S ≤ gain r k p := by
      unfold gain
      split
      · exact h.high_le
      · exact h.low_le
    generalize (if 1 ≤ width p (k+1) then hi else lo : ℕ) = F at factor
    have down : ((x*F/S : ℕ):ℝ) ≤ x*gain r k p := by
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left factor (Nat.cast_nonneg _)
    calc ((x*F/S : ℕ):ℝ) / S * product r (erase k p) ks
        ≤ x*gain r k p / S * product r (erase k p) ks :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right down hS.le) (product_pos hr _ _).le
      _ = x / S * (product r (erase k p) ks * gain r k p) := by ring

/-- The rounded factor of a list, as a rational number. -/
def factor (S lo hi : ℕ) (p : Code) (ks : List ℕ) : ℝ := floors S lo hi S p ks / S

theorem factor_nn (S lo hi : ℕ) (p : Code) (ks : List ℕ) : 0 ≤ factor S lo hi p ks :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem factor_le {S lo hi : ℕ} (hr : SmallRoot g r) (h : Floors r S lo hi) (p : Code)
    (ks : List ℕ) : factor S lo hi p ks ≤ product r p ks := by
  have hS : (0:ℝ) < S := by exact_mod_cast h.scale
  have f := floors_le hr h S p ks
  rwa [div_self hS.ne',one_mul] at f

/-- With positive scale and nothing deleted the rounded factor is exactly one. -/
theorem factor_nil {S : ℕ} (lo hi : ℕ) (scale : 0 < S) (p : Code) :
    factor S lo hi p [] = 1 := div_self (Nat.cast_ne_zero.mpr scale.ne')

/-- One integer amount `x`, times the rounded factor, rounded down again. -/
def scaled (S lo hi x : ℕ) (p : Code) (ks : List ℕ) : ℕ := x*floors S lo hi S p ks/S

theorem scaled_le (S lo hi x : ℕ) (p : Code) (ks : List ℕ) :
    (scaled S lo hi x p ks : ℝ) / S ≤ factor S lo hi p ks * (x / S) := by
  have down : (scaled S lo hi x p ks : ℝ) ≤ x * factor S lo hi p ks := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_mul,mul_div_assoc]
    exact le_rfl
  exact (div_le_div_of_nonneg_right down (Nat.cast_nonneg _)).trans_eq (by ring)

theorem scaled_nil {S : ℕ} (lo hi : ℕ) (scale : 0 < S) (x : ℕ) (p : Code) :
    scaled S lo hi x p [] = x := Nat.mul_div_cancel x scale

end
end Domino.Checker.Direct.Cuts.Copy

module

public import Growth1324.Upper.Reader
public import Mathlib.Data.ENat.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # A gap with a reserve

A gap before an opening of the first row emits letters of the second row. It may descend at most `m` levels below its
start, with `m = ⊤` for no restriction. Values are bounded functions of the reserve and the mask. The two equations
of this file have one solution each, because their linear part is a contraction.

* `gapVal Φ m i`: the value before a gap with reserve `m`, if `Φ` is the value after it.
* `fallVal Y m i`: the value of `Y` at the first moment when the second row is `m + 1` levels below its start, with no
  opening of the first row before.
* `gapVal_split`: a gap with a larger reserve either respects the smaller one or falls through it.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-- A value for every reserve and mask. -/
abbrev Val := ℕ∞ → Mask → ℝ

def Bdd (Φ : Val) : Prop := ∃ C, ∀ m i, |Φ m i| ≤ C

theorem enat_cases (m : ℕ∞) : m = 0 ∨ ∃ k, m = k + 1 := by
  rcases eq_or_ne m 0 with h | h
  · exact .inl h
  · exact .inr ⟨m - 1, (tsub_add_cancel_of_le (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h))).symm⟩

theorem enat_pred (k : ℕ∞) : k + 1 - 1 = k := by
  induction k using ENat.recTopCoe with
  | top => rfl
  | coe a => exact_mod_cast Nat.add_sub_cancel a 1

theorem enat_succ_ne (k : ℕ∞) : k + 1 ≠ 0 := by simp

theorem Bdd.nonneg {Φ : Val} (h : Bdd Φ) : ∃ C, 0 ≤ C ∧ ∀ m i, |Φ m i| ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (abs_nonneg _).trans (hC 0 0), hC⟩

theorem Bdd.add {Φ Ψ : Val} (h : Bdd Φ) (k : Bdd Ψ) : Bdd (Φ + Ψ) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨E, hE⟩ := k
  exact ⟨C + E, fun m i => (abs_add_le _ _).trans (add_le_add (hC m i) (hE m i))⟩

theorem Bdd.smul {Φ : Val} (h : Bdd Φ) (c : ℝ) : Bdd (c • Φ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|c| * C, fun m i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC m i) (abs_nonneg c)

theorem Bdd.sub {Φ Ψ : Val} (h : Bdd Φ) (k : Bdd Ψ) : Bdd (Φ - Ψ) := by
  have := h.add (k.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem Bdd.zero : Bdd 0 := ⟨0, fun _ _ => by simp⟩

/-- Every function of the mask alone is bounded. -/
theorem bdd_mask (Y : Mask → ℝ) : Bdd fun _ => Y := by
  refine ⟨∑ i, |Y i|, fun _ i => ?_⟩
  exact single_le_sum (f := fun i => |Y i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem Bdd.shift {Φ : Val} (h : Bdd Φ) (f : ℕ∞ → ℕ∞) : Bdd fun m => Φ (f m) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun m i => hC (f m) i⟩

variable (R : Reader)

theorem α_pos : 0 < R.α := sub_pos.2 R.s_lt
theorem α_add : R.α + R.s = 1 := by simp [Reader.α]
theorem cl_pos (i : Mask) : 0 < 1 - R.q i := sub_pos.2 (R.q_lt i)

/-- The linear part of the equations: an opening raises the reserve, a closing lowers it and costs `s`. -/
def lin (X : Val) : Val := fun m i =>
  R.q i * X (m + 1) (up i) + (1 - R.q i) * (if m = 0 then 0 else R.s * X (m - 1) (down i))

theorem lin_zero (X : Val) (i : Mask) : lin R X 0 i = R.q i * X (0 + 1) (up i) := by simp [lin]

theorem lin_succ (X : Val) (k : ℕ∞) (i : Mask) :
    lin R X (k + 1) i = R.q i * X (k + 1 + 1) (up i) + (1 - R.q i) * (R.s * X k (down i)) := by
  simp [lin]

theorem exists_rate : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, R.q i + (1 - R.q i) * R.s ≤ ρ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ (fun i => R.q i + (1 - R.q i) * R.s) univ_nonempty
  refine ⟨R.q j + (1 - R.q j) * R.s, ?_, ?_, fun i => hj i (mem_univ i)⟩
  · have := R.q_pos j
    have := cl_pos R j
    have := R.s_pos
    positivity
  · nlinarith [cl_pos R j, R.s_lt]

/-- The linear part keeps lower bounds up to a factor. -/
theorem lin_lower {ρ c : ℝ} (hρ : ∀ i, R.q i + (1 - R.q i) * R.s ≤ ρ) (hc : 0 ≤ c) {X : Val}
    (h : ∀ m i, -c ≤ X m i) (m : ℕ∞) (i : Mask) : -(ρ * c) ≤ lin R X m i := by
  have h1 := R.q_pos i
  have h2 := cl_pos R i
  have h3 := R.s_pos
  have h4 := mul_le_mul_of_nonneg_right (hρ i) hc
  rcases enat_cases m with rfl | ⟨k, rfl⟩
  · rw [lin_zero]
    have := mul_le_mul_of_nonneg_left (h (0 + 1) (up i)) h1.le
    have : 0 ≤ (1 - R.q i) * R.s * c := by positivity
    nlinarith
  · rw [lin_succ]
    have := mul_le_mul_of_nonneg_left (h (k + 1 + 1) (up i)) h1.le
    have := mul_le_mul_of_nonneg_left (h k (down i)) (mul_pos h2 h3).le
    nlinarith

/-- A bounded value above its own linear part is not negative. -/
theorem nonneg_of_lin_le {X : Val} (hb : Bdd X) (h : ∀ m i, lin R X m i ≤ X m i) (m : ℕ∞) (i : Mask) :
    0 ≤ X m i := by
  obtain ⟨C, hC, hX⟩ := hb.nonneg
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_rate R
  have key : ∀ n : ℕ, ∀ m i, -(ρ ^ n * C) ≤ X m i := by
    intro n
    induction n with
    | zero => intro m i; simpa using (abs_le.1 (hX m i)).1
    | succ n ih =>
      intro m i
      have := (lin_lower R hρ (by positivity) ih m i).trans (h m i)
      rw [pow_succ]
      linarith
  have lim : Filter.Tendsto (fun n : ℕ => -(ρ ^ n * C)) Filter.atTop (nhds (-(0 * C))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const C).neg
  have := le_of_tendsto' lim fun n => key n m i
  simpa using this

theorem lin_add (X Y : Val) : lin R (X + Y) = lin R X + lin R Y := by
  funext m i
  simp only [lin, Pi.add_apply]
  split <;> ring

theorem lin_smul (c : ℝ) (X : Val) : lin R (c • X) = c • lin R X := by
  funext m i
  simp only [lin, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem lin_sub (X Y : Val) : lin R (X - Y) = lin R X - lin R Y := by
  funext m i
  simp only [lin, Pi.sub_apply]
  split <;> ring

/-- A bounded value equal to its own linear part is zero. -/
theorem eq_zero_of_lin {X : Val} (hb : Bdd X) (h : lin R X = X) : X = 0 := by
  funext m i
  refine le_antisymm ?_ (nonneg_of_lin_le R hb (fun m i => (congrFun (congrFun h m) i).le) m i)
  have := nonneg_of_lin_le R (hb.smul (-1)) (fun m i => by rw [lin_smul, h]) m i
  simpa using this

theorem abs_lin_le {ρ c : ℝ} (hρ : ∀ i, R.q i + (1 - R.q i) * R.s ≤ ρ) (hc : 0 ≤ c) {X : Val}
    (h : ∀ m i, |X m i| ≤ c) (m : ℕ∞) (i : Mask) : |lin R X m i| ≤ ρ * c := by
  refine abs_le.2 ⟨lin_lower R hρ hc (fun m i => (abs_le.1 (h m i)).1) m i, ?_⟩
  have := lin_lower R hρ hc (X := (-1 : ℝ) • X) (fun m i => by
    simpa using (abs_le.1 (h m i)).2) m i
  rw [lin_smul] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- The solution of `X = b + lin X`. -/
def sol (b : Val) : Val := fun m i => ∑' n : ℕ, ((lin R)^[n] b) m i

theorem iterate_lin_le {ρ C : ℝ} (h0 : 0 ≤ ρ) (hρ : ∀ i, R.q i + (1 - R.q i) * R.s ≤ ρ) (hC : 0 ≤ C) {b : Val}
    (hb : ∀ m i, |b m i| ≤ C) (n : ℕ) : ∀ m i, |((lin R)^[n] b) m i| ≤ ρ ^ n * C := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro m i
    rw [Function.iterate_succ_apply', pow_succ]
    refine (abs_lin_le R hρ (by positivity) ih m i).trans (le_of_eq (by ring))

theorem summable_iterate {b : Val} (hb : Bdd b) (m : ℕ∞) (i : Mask) :
    Summable fun n : ℕ => ((lin R)^[n] b) m i := by
  obtain ⟨C, hC, hX⟩ := hb.nonneg
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_rate R
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right C)
    fun n => iterate_lin_le R h0 hρ hC hX n m i

theorem Bdd.sol {b : Val} (hb : Bdd b) : Bdd (sol R b) := by
  obtain ⟨C, hC, hX⟩ := hb.nonneg
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_rate R
  refine ⟨∑' n : ℕ, ρ ^ n * C, fun m i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right C).hasSum
    fun n => iterate_lin_le R h0 hρ hC hX n m i

theorem sol_eq {b : Val} (hb : Bdd b) : sol R b = b + lin R (sol R b) := by
  funext m i
  have hs := summable_iterate R hb
  rw [Pi.add_apply, Pi.add_apply, sol, (hs m i).tsum_eq_zero_add]
  congr 1
  simp only [Function.iterate_succ_apply', lin]
  split
  · simp [sol, tsum_mul_left]
  · rw [((hs _ _).mul_left _).tsum_add (((hs _ _).mul_left _).mul_left _)]
    simp only [tsum_mul_left, sol]

theorem sol_unique {b X : Val} (hb : Bdd b) (hX : Bdd X) (h : X = b + lin R X) : X = sol R b := by
  have : X - sol R b = 0 := by
    refine eq_zero_of_lin R (hX.sub (hb.sol R)) ?_
    rw [lin_sub]
    nth_rewrite 2 [h]
    nth_rewrite 2 [sol_eq R hb]
    abel
  exact sub_eq_zero.1 this

theorem sol_add {b c : Val} (hb : Bdd b) (hc : Bdd c) : sol R (b + c) = sol R b + sol R c := by
  symm
  refine sol_unique R (hb.add hc) ((hb.sol R).add (hc.sol R)) ?_
  rw [lin_add]
  nth_rewrite 1 [sol_eq R hb, sol_eq R hc]
  abel

theorem sol_smul {b : Val} (hb : Bdd b) (c : ℝ) : sol R (c • b) = c • sol R b := by
  symm
  refine sol_unique R (hb.smul c) ((hb.sol R).smul c) ?_
  rw [lin_smul, ← smul_add, ← sol_eq R hb]

/-- Comparison: a bounded value above `b + lin X` is above the solution. -/
theorem sol_le {b X : Val} (hb : Bdd b) (hX : Bdd X) (h : ∀ m i, b m i + lin R X m i ≤ X m i) (m : ℕ∞) (i : Mask) :
    sol R b m i ≤ X m i := by
  have := nonneg_of_lin_le R (hX.sub (hb.sol R)) (fun m i => by
    rw [lin_sub]
    have e := congrFun (congrFun (sol_eq R hb) m) i
    have := h m i
    simp only [Pi.add_apply, Pi.sub_apply] at *
    linarith) m i
  simpa using this

theorem sol_mono {b c : Val} (hb : Bdd b) (hc : Bdd c) (h : ∀ m i, b m i ≤ c m i) (m : ℕ∞) (i : Mask) :
    sol R b m i ≤ sol R c m i := by
  refine sol_le R hb (hc.sol R) (fun m i => ?_) m i
  have e := congrFun (congrFun (sol_eq R hc) m) i
  rw [e]
  simpa using h m i

/-! ## The gap -/

/-- The part of a gap that stops right after the next closing. -/
def stopVal (Φ : Val) : Val := fun m i => (1 - R.q i) * (if m = 0 then 0 else R.α * Φ (m - 1) (down i))

/-- The value after a decision to continue, before the next letter. -/
def tokenVal (Φ : Val) : Val := sol R (stopVal R Φ)

def gapVal (Φ : Val) : Val := fun m i => R.α * Φ m i + R.s * tokenVal R Φ m i

theorem stopVal_zero (Φ : Val) (i : Mask) : stopVal R Φ 0 i = 0 := by simp [stopVal]

theorem stopVal_succ (Φ : Val) (k : ℕ∞) (i : Mask) :
    stopVal R Φ (k + 1) i = (1 - R.q i) * (R.α * Φ k (down i)) := by simp [stopVal]

theorem Bdd.stopVal {Φ : Val} (h : Bdd Φ) : Bdd (stopVal R Φ) := by
  obtain ⟨C, hC, hX⟩ := h.nonneg
  refine ⟨C, fun m i => ?_⟩
  have h1 := cl_pos R i
  have h2 := R.q_pos i
  have h3 := α_pos R
  have h4 := R.s_pos
  have h5 := α_add R
  rcases enat_cases m with rfl | ⟨k, rfl⟩
  · simpa [stopVal_zero] using hC
  · rw [stopVal_succ, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h3]
    calc (1 - R.q i) * (R.α * |Φ k (down i)|) ≤ 1 * (1 * C) := by
          gcongr
          · linarith
          · linarith
          · exact hX _ _
      _ = C := by ring

theorem Bdd.tokenVal {Φ : Val} (h : Bdd Φ) : Bdd (tokenVal R Φ) := (h.stopVal R).sol R

theorem Bdd.gapVal {Φ : Val} (h : Bdd Φ) : Bdd (gapVal R Φ) :=
  (h.smul R.α).add ((h.tokenVal R).smul R.s)

theorem tokenVal_zero {Φ : Val} (h : Bdd Φ) (i : Mask) :
    tokenVal R Φ 0 i = R.q i * tokenVal R Φ (0 + 1) (up i) := by
  have := congrFun (congrFun (sol_eq R (h.stopVal R)) 0) i
  rwa [Pi.add_apply, Pi.add_apply, stopVal_zero, lin_zero, zero_add] at this

theorem tokenVal_succ {Φ : Val} (h : Bdd Φ) (k : ℕ∞) (i : Mask) :
    tokenVal R Φ (k + 1) i = R.q i * tokenVal R Φ (k + 1 + 1) (up i) + (1 - R.q i) * gapVal R Φ k (down i) := by
  have := congrFun (congrFun (sol_eq R (h.stopVal R)) (k + 1)) i
  rw [Pi.add_apply, Pi.add_apply, stopVal_succ, lin_succ] at this
  rw [tokenVal, this, gapVal, tokenVal]
  ring

theorem stopVal_add (Φ Ψ : Val) : stopVal R (Φ + Ψ) = stopVal R Φ + stopVal R Ψ := by
  funext m i
  simp only [stopVal, Pi.add_apply]
  split <;> ring

theorem stopVal_smul (c : ℝ) (Φ : Val) : stopVal R (c • Φ) = c • stopVal R Φ := by
  funext m i
  simp only [stopVal, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem gapVal_add {Φ Ψ : Val} (h : Bdd Φ) (k : Bdd Ψ) : gapVal R (Φ + Ψ) = gapVal R Φ + gapVal R Ψ := by
  funext m i
  simp only [gapVal, tokenVal, stopVal_add, sol_add R (h.stopVal R) (k.stopVal R), Pi.add_apply]
  ring

theorem gapVal_smul {Φ : Val} (h : Bdd Φ) (c : ℝ) : gapVal R (c • Φ) = c • gapVal R Φ := by
  funext m i
  simp only [gapVal, tokenVal, stopVal_smul, sol_smul R (h.stopVal R), Pi.smul_apply, smul_eq_mul]
  ring

/-- A closing always leaves a mask after which an opening of the first row may come. -/
theorem site_down (i : Mask) : Site (down i) := by
  revert i
  unfold Site down
  decide +kernel

/-- Before a gap only the values at sites matter. -/
theorem tokenVal_mono {Φ Ψ : Val} (h : Bdd Φ) (k : Bdd Ψ) (hle : ∀ m i, Site i → Φ m i ≤ Ψ m i) (m : ℕ∞) (i : Mask) :
    tokenVal R Φ m i ≤ tokenVal R Ψ m i := by
  refine sol_mono R (h.stopVal R) (k.stopVal R) (fun m i => ?_) m i
  rcases enat_cases m with rfl | ⟨j, rfl⟩
  · simp [stopVal_zero]
  · rw [stopVal_succ, stopVal_succ]
    have h1 := cl_pos R i
    have h3 := α_pos R
    have := hle j _ (site_down i)
    gcongr

theorem gapVal_mono {Φ Ψ : Val} (h : Bdd Φ) (k : Bdd Ψ) (hle : ∀ m i, Site i → Φ m i ≤ Ψ m i) (m : ℕ∞) (i : Mask)
    (hi : Site i) : gapVal R Φ m i ≤ gapVal R Ψ m i := by
  have h3 := α_pos R
  have h4 := R.s_pos
  have h1 := hle m i hi
  have h2 := tokenVal_mono R h k hle m i
  unfold gapVal
  gcongr

theorem tokenVal_nonneg {Φ : Val} (h : Bdd Φ) (h0 : ∀ m i, 0 ≤ Φ m i) (m : ℕ∞) (i : Mask) :
    0 ≤ tokenVal R Φ m i := by
  refine nonneg_of_lin_le R (h.tokenVal R) (fun m i => ?_) m i
  have e := congrFun (congrFun (sol_eq R (h.stopVal R)) m) i
  rw [tokenVal]
  rw [e]
  have h1 := cl_pos R i
  have h3 := α_pos R
  have : 0 ≤ stopVal R Φ m i := by
    unfold stopVal
    split
    · simp
    · have := h0 (m - 1) (down i)
      positivity
  simpa using this

theorem gapVal_nonneg {Φ : Val} (h : Bdd Φ) (h0 : ∀ m i, 0 ≤ Φ m i) (m : ℕ∞) (i : Mask) : 0 ≤ gapVal R Φ m i := by
  have h3 := α_pos R
  have h4 := R.s_pos
  have h1 := h0 m i
  have h2 := tokenVal_nonneg R h h0 m i
  unfold gapVal
  positivity

/-- A gap keeps upper bounds. -/
theorem tokenVal_le {Φ : Val} {C : ℝ} (hC : 0 ≤ C) (h : Bdd Φ) (hle : ∀ m i, Φ m i ≤ C) (m : ℕ∞) (i : Mask) :
    tokenVal R Φ m i ≤ C := by
  refine sol_le R (X := fun _ _ => C) (h.stopVal R) ⟨C, fun _ _ => (abs_of_nonneg hC).le⟩ (fun m i => ?_) m i
  have h1 := cl_pos R i
  have h2 := R.q_pos i
  have h3 := α_pos R
  have h4 := R.s_pos
  have h5 := α_add R
  rcases enat_cases m with rfl | ⟨k, rfl⟩
  · rw [stopVal_zero, lin_zero]
    nlinarith
  · rw [stopVal_succ, lin_succ]
    have := mul_le_mul_of_nonneg_left (hle k (down i)) (mul_pos h1 h3).le
    have e : (1 - R.q i) * (R.α + R.s) * C = (1 - R.q i) * C := by rw [h5, mul_one]
    linarith

theorem gapVal_le {Φ : Val} {C : ℝ} (hC : 0 ≤ C) (h : Bdd Φ) (hle : ∀ m i, Φ m i ≤ C) (m : ℕ∞) (i : Mask) :
    gapVal R Φ m i ≤ C := by
  have h3 := α_pos R
  have h4 := R.s_pos
  have h5 := α_add R
  have := mul_le_mul_of_nonneg_left (hle m i) h3.le
  have := mul_le_mul_of_nonneg_left (tokenVal_le R hC h hle m i) h4.le
  unfold gapVal
  nlinarith

theorem abs_gapVal_le {Φ : Val} {C : ℝ} (hC : 0 ≤ C) (hle : ∀ m i, |Φ m i| ≤ C) (m : ℕ∞) (i : Mask) :
    |gapVal R Φ m i| ≤ C := by
  have h : Bdd Φ := ⟨C, hle⟩
  refine abs_le.2 ⟨?_, gapVal_le R hC h (fun m i => (abs_le.1 (hle m i)).2) m i⟩
  have := gapVal_le R hC (h.smul (-1)) (fun m i => by simpa using neg_le.1 (abs_le.1 (hle m i)).1) m i
  rw [gapVal_smul R h] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

/-! ## The descent through the reserve -/

/-- The value of `Y` at a closing that ends the descent. -/
def endVal (Y : Mask → ℝ) : Val := fun m i => (1 - R.q i) * (if m = 0 then R.s * Y (down i) else 0)

def fallVal (Y : Mask → ℝ) : Val := sol R (endVal R Y)

theorem endVal_zero (Y : Mask → ℝ) (i : Mask) : endVal R Y 0 i = (1 - R.q i) * (R.s * Y (down i)) := by
  simp [endVal]

theorem endVal_succ (Y : Mask → ℝ) (k : ℕ∞) (i : Mask) : endVal R Y (k + 1) i = 0 := by simp [endVal]

theorem bdd_endVal (Y : Mask → ℝ) : Bdd (endVal R Y) := by
  refine ⟨∑ i, |(1 - R.q i) * (R.s * Y (down i))|, fun m i => ?_⟩
  rcases enat_cases m with rfl | ⟨k, rfl⟩
  · rw [endVal_zero]
    exact single_le_sum (f := fun i => |(1 - R.q i) * (R.s * Y (down i))|) (fun _ _ => abs_nonneg _) (mem_univ i)
  · rw [endVal_succ, abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _

theorem bdd_fallVal (Y : Mask → ℝ) : Bdd (fallVal R Y) := (bdd_endVal R Y).sol R

theorem fallVal_zero (Y : Mask → ℝ) (i : Mask) :
    fallVal R Y 0 i = R.q i * fallVal R Y (0 + 1) (up i) + (1 - R.q i) * (R.s * Y (down i)) := by
  have := congrFun (congrFun (sol_eq R (bdd_endVal R Y)) 0) i
  rw [Pi.add_apply, Pi.add_apply, endVal_zero, lin_zero] at this
  rw [fallVal, this]
  ring

theorem fallVal_succ (Y : Mask → ℝ) (k : ℕ∞) (i : Mask) :
    fallVal R Y (k + 1) i
      = R.q i * fallVal R Y (k + 1 + 1) (up i) + (1 - R.q i) * (R.s * fallVal R Y k (down i)) := by
  have := congrFun (congrFun (sol_eq R (bdd_endVal R Y)) (k + 1)) i
  rwa [Pi.add_apply, Pi.add_apply, endVal_succ, lin_succ, zero_add] at this

theorem fallVal_nonneg {Y : Mask → ℝ} (h : ∀ i, 0 ≤ Y i) (m : ℕ∞) (i : Mask) : 0 ≤ fallVal R Y m i := by
  refine nonneg_of_lin_le R (bdd_fallVal R Y) (fun m i => ?_) m i
  have e := congrFun (congrFun (sol_eq R (bdd_endVal R Y)) m) i
  rw [fallVal]
  rw [e]
  have h1 := cl_pos R i
  have h3 := R.s_pos
  have : 0 ≤ endVal R Y m i := by
    unfold endVal
    have := h (down i)
    split <;> positivity
  simpa using this

theorem fallVal_le {Y : Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, Y i ≤ C) (m : ℕ∞) (i : Mask) :
    fallVal R Y m i ≤ C := by
  refine sol_le R (X := fun _ _ => C) (bdd_endVal R Y) ⟨C, fun _ _ => (abs_of_nonneg hC).le⟩ (fun m i => ?_) m i
  have h1 := cl_pos R i
  have h2 := R.q_pos i
  have h3 := R.s_lt
  have h4 := R.s_pos
  rcases enat_cases m with rfl | ⟨k, rfl⟩
  · rw [endVal_zero, lin_zero]
    have := mul_le_mul_of_nonneg_left (h (down i)) (mul_pos h1 h4).le
    nlinarith [mul_nonneg (mul_nonneg h1.le (sub_nonneg.2 h3.le)) hC]
  · rw [endVal_succ, lin_succ]
    nlinarith [mul_nonneg (mul_nonneg h1.le (sub_nonneg.2 h3.le)) hC]

theorem fallVal_add (Y Z : Mask → ℝ) : fallVal R (Y + Z) = fallVal R Y + fallVal R Z := by
  unfold fallVal
  rw [← sol_add R (bdd_endVal R Y) (bdd_endVal R Z)]
  congr 1
  funext m i
  simp only [endVal, Pi.add_apply]
  split <;> ring

theorem fallVal_smul (c : ℝ) (Y : Mask → ℝ) : fallVal R (c • Y) = c • fallVal R Y := by
  unfold fallVal
  rw [← sol_smul R (bdd_endVal R Y)]
  congr 1
  funext m i
  simp only [endVal, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem abs_fallVal_le {Y : Mask → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |Y i| ≤ C) (m : ℕ∞) (i : Mask) :
    |fallVal R Y m i| ≤ C := by
  refine abs_le.2 ⟨?_, fallVal_le R hC (fun i => (abs_le.1 (h i)).2) m i⟩
  have := fallVal_le R hC (Y := (-1 : ℝ) • Y) (fun i => by simpa using neg_le.1 (abs_le.1 (h i)).1) m i
  rw [fallVal_smul] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- A descent by `m + 1` levels after one by `b + 1` levels. -/
theorem fallVal_comp (Y : Mask → ℝ) (m b : ℕ∞) : fallVal R Y (m + b + 1) = fallVal R (fallVal R Y b) m := by
  have hb : Bdd fun m => fallVal R Y (m + b + 1) := (bdd_fallVal R Y).shift fun m => m + b + 1
  have key : (fun m => fallVal R Y (m + b + 1)) - fallVal R (fallVal R Y b) = 0 := by
    refine eq_zero_of_lin R (hb.sub (bdd_fallVal R _)) ?_
    funext m i
    rw [lin_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    rcases enat_cases m with rfl | ⟨k, rfl⟩
    · rw [lin_zero, lin_zero, fallVal_zero R (fallVal R Y b), show (0 : ℕ∞) + b + 1 = b + 1 by simp,
        fallVal_succ R Y b, show (0 : ℕ∞) + 1 + b + 1 = b + 1 + 1 by rw [zero_add, add_comm 1 b]]
      ring
    · rw [lin_succ, lin_succ, fallVal_succ R (fallVal R Y b) k i, fallVal_succ R Y (k + 1 + b),
        show k + 1 + b = k + b + 1 by rw [add_right_comm], show k + 1 + 1 + b + 1 = k + b + 1 + 1 + 1 by
          rw [add_right_comm (k + 1) 1 b, add_right_comm k 1 b]]
  exact congrFun (sub_eq_zero.1 key) m

/-- A gap with reserve `m + b + 1` either descends at most `m` levels, or it falls by `m + 1` levels and goes on with
reserve `b`. -/
theorem gapVal_split {Φ : Val} (h : Bdd Φ) (m b : ℕ∞) (i : Mask) :
    gapVal R Φ (m + b + 1) i = gapVal R (fun n => Φ (n + b + 1)) m i + fallVal R (gapVal R Φ b) m i := by
  have h' : Bdd fun n => Φ (n + b + 1) := h.shift fun n => n + b + 1
  have hb : Bdd fun m => tokenVal R Φ (m + b + 1) := (h.tokenVal R).shift fun m => m + b + 1
  have key : R.s • ((fun m => tokenVal R Φ (m + b + 1)) - tokenVal R (fun n => Φ (n + b + 1)))
      - fallVal R (gapVal R Φ b) = 0 := by
    refine eq_zero_of_lin R (((hb.sub (h'.tokenVal R)).smul _).sub (bdd_fallVal R _)) ?_
    funext m i
    rw [lin_sub, lin_smul, lin_sub]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases enat_cases m with rfl | ⟨k, rfl⟩
    · rw [lin_zero, lin_zero, lin_zero, fallVal_zero, tokenVal_zero R h', show (0 : ℕ∞) + b + 1 = b + 1 by simp,
        tokenVal_succ R h b, show (0 : ℕ∞) + 1 + b + 1 = b + 1 + 1 by rw [zero_add, add_comm 1 b]]
      ring
    · rw [lin_succ, lin_succ, lin_succ, fallVal_succ R _ k i, tokenVal_succ R h' k i,
        tokenVal_succ R h (k + 1 + b),
        show k + 1 + b = k + b + 1 by rw [add_right_comm], show k + 1 + 1 + b + 1 = k + b + 1 + 1 + 1 by
          rw [add_right_comm (k + 1) 1 b, add_right_comm k 1 b]]
      unfold gapVal
      ring
  have := congrFun (congrFun key m) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  unfold gapVal at this ⊢
  linarith

end Growth1324.Upper.Survival

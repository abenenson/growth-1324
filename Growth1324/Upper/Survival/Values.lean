module

public import Growth1324.Upper.Survival.Stack
public import Growth1324.Upper.Survival.Words

/-! # The survival values and the backward step

The recursions for the values without restriction and for the values below a new opening hold for the process. A gap
with a finite reserve is bounded by the first nine descents, because later descents end in the mask zero.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

variable (R : Reader)

/-- The value one, for every reserve. -/
def one : Val := fun _ _ => 1

theorem bdd_one : Bdd one := ⟨1, fun _ _ => by simp [one]⟩

/-! ## A gap without restriction -/

theorem tokenVal_top {Φ : Val} (h : Bdd Φ) {T : Mask → ℝ}
    (hT : ∀ i, T i = R.q i * T (up i) + (1 - R.q i) * (R.α * Φ ⊤ (down i) + R.s * T (down i))) (i : Mask) :
    tokenVal R Φ ⊤ i = T i := by
  let X : Val := fun m i => if m = ⊤ then tokenVal R Φ ⊤ i - T i else 0
  have hX : Bdd X := by
    obtain ⟨C, hC, hY⟩ := (bdd_mask fun i => tokenVal R Φ ⊤ i - T i).nonneg
    refine ⟨C, fun m i => ?_⟩
    simp only [X]
    split
    · exact hY 0 i
    · simpa using hC
  have key : lin R X = X := by
    funext m i
    by_cases hm : m = ⊤
    · subst hm
      have e1 := lin_succ R X ⊤ i
      have e2 := tokenVal_succ R h ⊤ i
      simp only [top_add] at e1 e2
      rw [e1]
      simp only [X, ite_true]
      rw [e2, hT i, gapVal]
      ring
    · rcases enat_cases m with rfl | ⟨k, rfl⟩
      · rw [lin_zero]
        simp [X]
      · have hk : k ≠ ⊤ := fun e => hm (by rw [e]; rfl)
        have hk' : k + 1 + 1 ≠ ⊤ := by simpa using hk
        rw [lin_succ]
        simp only [X, ite_eq_right hm, ite_eq_right hk, ite_eq_right hk', mul_zero, add_zero]
  have := congrFun (congrFun (eq_zero_of_lin R hX key) ⊤) i
  simp only [X, ite_true, Pi.zero_apply] at this
  linarith

variable {R} {D H : ℕ → Forest → Mask → ℝ}

section Values
variable (h : DescentEqs R D H) {T : (Mask → ℝ) → Mask → ℝ}
  (hT : ∀ Y i, T Y i = R.q i * T Y (up i) + (1 - R.q i) * (R.α * Y (down i) + R.s * T Y (down i)))
  {fr ch : Forest → Mask → ℝ} (h0 : ∀ i, fr .nil i = 1)
  (h1 : ∀ A B i, fr (.node A B) i
    = R.α * (fr (A.join B) i - cutLt (fun I J => total H I (fr (J.join B)) i) A)
      + R.s * T (fun j => fr (A.join B) j - cutLt (fun I J => total H I (fr (J.join B)) j) A) i)
  (hc : ∀ F i, ch F i = fr F i - cutLt (fun I J => total H I (fr J) i) F)
include h hT h0 h1

/-- The values without an earlier restriction. -/
theorem free_eq_read (F : Forest) : fr F = read R F one ⊤ := by
  refine size_rec (p := fun F => fr F = read R F one ⊤) (fun F ih => ?_) F
  funext i
  cases F with
  | nil => exact h0 i
  | node A B =>
    have hK : Bdd (read R B one) := bdd_one.read R B
    have hin := bdd_one.inner R A B
    have key : (fun j => fr (A.join B) j - cutLt (fun I J => total H I (fr (J.join B)) j) A)
        = fun j => read R A (fun n => read R B one (⊤ + n)) 0 j := by
      funext j
      have e := read_remove R A hK 0 ⊤ j
      simp only [top_add, add_top] at e ⊢
      rw [← read_join] at e
      rw [ih (A.join B) (by rw [size_join]; simp [size]), e]
      have : cutLt (fun I J => total H I (fr (J.join B)) j) A
          = cutLt (fun I J => descVal R I (read R J (read R B one) ⊤) 0 j) A := by
        refine cutLt_congr fun I J e hJ => ?_
        have hs := congrArg size e
        rw [size_join] at hs
        rw [(h.first_descent I _ j).1, ih (J.join B) (by rw [size_join]; simp only [size]; omega), read_join]
      rw [this]
      ring
    have e2 := tokenVal_top R hin (T := T fun j => fr (A.join B) j - cutLt (fun I J => total H I (fr (J.join B)) j) A)
      (fun i => (hT _ i).trans (congrArg (fun t => R.q i * T _ (up i) + (1 - R.q i) * (R.α * t + R.s * T _ (down i)))
        (congrFun key (down i)))) i
    rw [h1, read_node, gapVal, e2]
    congr 2
    exact congrFun key i

include hc

/-- The values below a new opening. -/
theorem child_eq_read (F : Forest) (i : Mask) : ch F i = read R F one 0 i := by
  have e := read_remove R F bdd_one 0 ⊤ i
  simp only [top_add, add_top] at e
  rw [hc, free_eq_read h hT h0 h1 F, e]
  have : cutLt (fun I J => total H I (fr J) i) F = cutLt (fun I J => descVal R I (read R J one ⊤) 0 i) F :=
    cutLt_congr fun I J _ _ => by rw [(h.first_descent I _ i).1, free_eq_read h hT h0 h1 J]
  rw [this]
  change _ + _ - _ = _
  rw [add_sub_cancel_right]
  rfl

end Values

/-! ## Many descents -/

section Descents
variable (h : DescentEqs R D H)
include h

theorem iterate_total (Y : Mask → ℝ) (n : ℕ) : (total H .nil)^[n + 1] Y = fallVal R Y n := by
  have e : ∀ W, total H .nil W = fallVal R W 0 := fun W => funext fun i => (h.first_descent .nil W i).1
  induction n with
  | zero => exact e Y
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, e, ← fallVal_comp]
    simp

omit h in
theorem fall_zero_mask (g : ℕ) : fall g 0 = 0 := by
  induction g with
  | zero => rw [fall_zero]; decide
  | succ g ih => rw [fall_succ, ih]; decide

omit h in
theorem fall_eq (g : ℕ) (i : Mask) : fall g i = double^[g] (down i) := by
  induction g with
  | zero => exact fall_zero i
  | succ g ih => rw [fall_succ, ih, ← Function.iterate_succ_apply' double]

omit h in
theorem down_iter_double (n g : ℕ) (i : Mask) : down^[n] (double^[g] i) = double^[g] (down^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, down_double_iter, ← Function.iterate_succ_apply' down]

omit h in
/-- After as many descents as there are pending openings in the mask, the mask is zero. -/
theorem iterate_total_zero {Y : Mask → ℝ} (hY : Y 0 = 0) (n : ℕ) : ∀ i, down^[n] i = 0 →
    (total H .nil)^[n] Y i = 0 := by
  induction n with
  | zero => intro i hi; rw [show i = 0 from hi]; exact hY
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply', total]
    refine (tsum_congr fun g => ?_).trans tsum_zero
    rw [ih, mul_zero]
    rw [fall_eq, down_iter_double, ← Function.iterate_succ_apply down, hi, double_zero]

omit h in
theorem down_nine (i : Mask) : down^[9] i = 0 := by
  revert i
  unfold down
  decide +kernel

theorem fallVal_eight (Y : Mask → ℝ) (i : Mask) : fallVal R Y 8 i = Y 0 * fallVal R (fun _ => 1) 8 i := by
  have h1 : fallVal R (Y + (-Y 0) • fun _ => 1) 8 i = 0 := by
    have := iterate_total_zero (H := H) (Y := Y + (-Y 0) • fun _ => 1) (by simp) 9 i (down_nine i)
    rwa [iterate_total h _ 8] at this
  rw [fallVal_add, fallVal_smul] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  linarith

/-- More than nine descents give a part of the value after nine. -/
theorem fallVal_large (l : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ (Y : Mask → ℝ) i,
    fallVal R Y ((8 + l : ℕ) : ℕ∞) i = a * fallVal R Y 8 i := by
  obtain ⟨-, sH, -, hH⟩ := h.summable .nil 0
  have a0 : 0 ≤ ∑' g, H g .nil 0 := tsum_nonneg fun g => (h.nonneg g .nil 0).2
  have hz : ∀ (Y : Mask → ℝ) (n : ℕ), (total H .nil)^[n] Y 0 = (∑' g, H g .nil 0) ^ n * Y 0 := by
    intro Y n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', total]
      simp only [fall_zero_mask, ih, tsum_mul_right]
      ring
  refine ⟨(∑' g, H g .nil 0) ^ l, pow_nonneg a0 l, pow_le_one₀ a0 hH, fun Y i => ?_⟩
  cases l with
  | zero => simp
  | succ l =>
    have e : fallVal R Y ((8 + (l + 1) : ℕ) : ℕ∞) = fallVal R (fallVal R Y l) 8 := by
      rw [← fallVal_comp]
      congr 1
    rw [e, fallVal_eight h, ← iterate_total h Y l, hz, fallVal_eight h Y]
    ring

omit h in
/-- A gap with a finite reserve, for a value of the mask alone. -/
theorem gapVal_reserve (g : Mask → ℝ) (n : ℕ∞) (i : Mask) :
    gapVal R (fun _ => g) n i = gapVal R (fun _ => g) ⊤ i - fallVal R (gapVal R (fun _ => g) ⊤) n i := by
  have := gapVal_split R (bdd_mask g) n ⊤ i
  simp only [add_top, top_add] at this
  linarith

end Descents

/-! ## Bounds on the process -/

theorem SBdd.sub_smul {K L : StackVal} (hK : SBdd K) (hL : SBdd L) (r : ℝ) : SBdd (K - r • L) := by
  obtain ⟨C, hC⟩ := hK
  obtain ⟨E, hE⟩ := hL
  refine ⟨C + |r| * E, fun m st i => ?_⟩
  refine (abs_sub _ _).trans (add_le_add (hC m st i) ?_)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hE m st i) (abs_nonneg r)

variable (R) in
theorem run_sub_smul (x : List (Fin 2)) {K L : StackVal} (hK : SBdd K) (hL : SBdd L) (r : ℝ) :
    run R x (K - r • L) = run R x K - r • run R x L := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    rcases fin2_cases e with rfl | rfl
    · rw [run_open, run_open, run_open, ih]
      funext m st i
      have b1 := (hK.run R x).top st
      have b2 := (hL.run R x).top st
      have := congrFun (congrFun (gapVal_add R b1 (b2.smul (-r))) m) i
      rw [gapVal_smul R b2] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg] at this
      simp only [push, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← this]
      congr 1
      funext m' j
      simp [sub_eq_add_neg]
    · rw [run_close, run_close, run_close, ih]
      funext m st i
      cases st <;> rfl

/-- Bounds at sites pass backwards through a row, one step `S` for each opening. -/
theorem run_le_iterate {S : (Mask → ℝ) → Mask → ℝ}
    (hS : ∀ g m i, Site i → gapVal R (fun _ => g) m i ≤ S g i) (x : List (Fin 2)) {K : StackVal} (hK : SBdd K)
    {f : Mask → ℝ} (h : ∀ m st i, Site i → K m st i ≤ f i) :
    ∀ m st i, Site i → run R x K m st i ≤ (S^[x.count 0] f) i := by
  induction x with
  | nil => exact h
  | cons e x ih =>
    intro m st i hi
    rcases fin2_cases e with rfl | rfl
    · rw [run_open, List.count_cons_self, Function.iterate_succ_apply']
      exact (gapVal_mono R ((hK.run R x).top st) (bdd_mask _) (fun m' j hj => ih 0 (m' :: st) j hj) m i hi).trans
        (hS _ m i hi)
    · rw [run_close, List.count_cons_of_ne (by decide)]
      cases st with
      | nil => exact ih m [] i hi
      | cons n st => exact ih (m + n) st i hi

variable (R) in
theorem run_mono (x : List (Fin 2)) {K L : StackVal} (hK : SBdd K) (hL : SBdd L)
    (h : ∀ m st i, Site i → K m st i ≤ L m st i) : ∀ m st i, Site i → run R x K m st i ≤ run R x L m st i := by
  induction x with
  | nil => exact h
  | cons e x ih =>
    intro m st i hi
    rcases fin2_cases e with rfl | rfl
    · rw [run_open, run_open]
      exact gapVal_mono R ((hK.run R x).top st) ((hL.run R x).top st) (fun m' j hj => ih 0 (m' :: st) j hj) m i hi
    · rw [run_close, run_close]
      cases st with
      | nil => exact ih m [] i hi
      | cons n st => exact ih (m + n) st i hi

/-- The value one, for every reserve and stack. -/
def ones : StackVal := fun _ _ _ => 1

theorem sbdd_ones : SBdd ones := ⟨1, fun _ _ _ => by simp [ones]⟩

theorem run_closings (n : ℕ) : run R (List.replicate n 1) ones = ones := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run_close, ih]
    funext m st i
    cases st <;> rfl

/-- Survival below a new opening depends only on the completed forest. -/
theorem run_complete {w : List (Fin 2)} {n : ℕ} {F : Forest} (hw : w ++ List.replicate n 1 = enc F)
    (m : ℕ∞) (st : List ℕ∞) (i : Mask) : run R w ones m st i = read R F one m i := by
  have e1 := run_append R w (List.replicate n 1) ones
  rw [run_closings, hw] at e1
  rw [← e1]
  have := run_enc_aux R F [] enc rfl (fun _ _ => rfl) ones m st i
  rwa [List.append_nil] at this

end Growth1324.Upper.Survival

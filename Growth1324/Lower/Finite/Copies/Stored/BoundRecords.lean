module

public import Growth1324.Lower.Finite.Copies.Scaled.ProvedStep
public import Growth1324.Lower.Finite.Copies.Gaps.InsertionPath
public import Growth1324.Lower.Finite.Copies.Gaps.GapNames

/-! # Recorded copies in the price table

`Growth1324.Lower.Finite.Copies.Gaps.InsertionPath` writes the service relation out and keeps its
own path functions. Here they are identified with `Assigned`, `Wider` and `Checked` and with the
paths of `Growth1324.Lower.Finite.Copies.Gaps.DeletionPath`. A family of recorded copies then gives
a price table. Its code is always the code of the label. Its budget holds the factor rounded down
after every step, and no site.

An empty code may be assigned anywhere, so it must keep the plain budget of
the seed. A copy of empty shape has no path and an empty source. Any other
copy serves its own length only.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump.Prices
open Finset Real Copy
noncomputable section

variable {ι κ : Type} {b : Prices ι} {g : ℕ} {r : ℝ} {S lo hi : ℕ} {c p : Code}

/-! ### The service relation -/

/-- The relation written out for insertion paths is `Prices.Assigned`. -/
theorem serves_iff {i : ι} : GapStep.Serves (b.code i) p ↔ b.Assigned p i :=
  ⟨Or.imp_right fun ⟨w,l,e⟩ ↦ ⟨w,⟨l,e⟩⟩,Or.imp_right fun ⟨w,e⟩ ↦ ⟨w,e.len,e.le⟩⟩

theorem lift_of_serves (h : GapStep.Serves c p) : Lift c p := by
  rcases h with rfl|⟨_,len,le⟩
  · exact Lift.of_nil p
  · exact Lift.of_wider ⟨len,le⟩

/-! ### One set of paths -/

theorem back_eq (k j : ℕ) : GapStep.back k j = Copy.back k j := by
  unfold GapStep.back Copy.back
  split <;> split <;> omega

theorem del_eq (p : Code) (k : ℕ) : GapStep.del p k = erase k p :=
  List.map_congr_left fun i _ ↦ congrArg (i+1 - ·) (back_eq k _)

theorem source_eq : ∀ (ks : List ℕ) (p : Code), GapStep.source p ks = erases p ks
  | [], _ => rfl
  | k::ks, p => by rw [GapStep.source,erases,del_eq,source_eq ks]

theorem legal_iff : ∀ (ks : List ℕ) (p : Code), GapStep.legal p ks ↔ inner p ks = true
  | [], _ => ⟨fun _ ↦ rfl,fun _ ↦ trivial⟩
  | k::ks, p => by
    rw [GapStep.legal,inner,Bool.and_eq_true,decide_eq_true_eq,del_eq,legal_iff ks]

theorem price_eq (r : ℝ) : ∀ (ks : List ℕ) (p : Code),
    GapStep.price (GapStep.cat r) p ks = product r p ks
  | [], _ => rfl
  | k::ks, p => by rw [GapStep.price,product,factor_eq,del_eq,price_eq r ks,mul_comm]

/-! ### The wrapper -/

section Wrapper
variable (hr : SmallRoot g r) (floor : Floors r S lo hi) (b : Prices ι)

/-- Recorded copies as `Copies`. Shape, path and source index come from
one record. The path factor is rounded down after each step. -/
def ofPaths (K : κ → GapStep.Copy b.code) : Copies r b κ :=
  ofLists hr floor b (fun a ↦ (K a).index) (fun a ↦ (K a).shape) (fun a ↦ (K a).path)
    (fun a ↦ (K a).whole) (fun a ↦ (legal_iff _ _).mp (K a).valid)
    (fun a ↦ source_eq (K a).path (K a).shape ▸ lift_of_serves (K a).serves)

variable (K : κ → GapStep.Copy b.code) (a : κ)

/-- **The label's code, not the source's.** -/
theorem ofPaths_code : (ofPaths hr floor b K).prices.code a = (K a).shape := rfl

theorem ofPaths_score (a c : κ) :
    (ofPaths hr floor b K).prices.score a c = b.score (K a).index (K c).index := rfl

/-- The whole budget. Nothing in it depends on a site. -/
theorem ofPaths_budget : (ofPaths hr floor b K).prices.budget a =
    floors S lo hi S (K a).shape (K a).path / S * b.budget (K a).index := rfl

/-- The rounded budget is at most the exact path price times the source budget. -/
theorem ofPaths_budget_le :
    (ofPaths hr floor b K).prices.budget a ≤ (K a).budget (GapStep.cat r) b.budget := by
  rw [GapStep.Copy.budget,price_eq]
  exact mul_le_mul_of_nonneg_right (factor_le hr floor _ _) (b.nn _)

/-- **The pair test**, for every ordered pair, from that of the sources. -/
theorem ofPaths_checked (test : b.Checked (rate g) (den g r)) :
    (ofPaths hr floor b K).prices.Checked (rate g) (den g r) :=
  (ofPaths hr floor b K).prices_checked hr test

/-- **The assignment** of each copy to its own label. -/
theorem ofPaths_assigned : (ofPaths hr floor b K).prices.Assigned (K a).shape a :=
  (ofPaths hr floor b K).assigned a

end Wrapper

/-! ### The empty source -/

/-- An empty shape has no path and an empty source. -/
theorem empty_key {code : ι → Code} (K : GapStep.Copy code) (h : K.shape = []) :
    K.path = [] ∧ code K.index = [] := by
  have v := K.valid
  have s := K.serves
  rw [h] at v s
  have e : K.path = [] := by
    cases hp : K.path with
    | nil => rfl
    | cons k ks =>
      rw [hp] at v
      exact absurd v.1.2 (Nat.not_lt_zero k)
  rw [e] at s
  exact ⟨e,s.elim id fun t ↦ List.length_eq_zero_iff.mp t.2.1⟩

/-- Such a copy keeps the budget of its source exactly. -/
theorem ofPaths_empty (hr : SmallRoot g r) (floor : Floors r S lo hi)
    (K : κ → GapStep.Copy b.code) {a : κ} (h : (K a).shape = []) :
    (ofPaths hr floor b K).prices.budget a = b.budget (K a).index := by
  rw [ofPaths_budget,(empty_key (K a) h).1,floors,
    div_self (Nat.cast_ne_zero.mpr floor.scale.ne'),one_mul]

/-- Required of every label row. Only the seed is empty. -/
structure Guard {code : ι → Code} (K : GapStep.Copy code) : Prop where
  label : K.shape ≠ []
  source : code K.index ≠ []

/-- A guarded copy is served by comparison of widths, never as an empty code. -/
theorem Guard.wider {K : GapStep.Copy b.code} (h : Guard K) :
    Wider (b.code K.index) (erases K.shape K.path) := by
  have s := K.serves.resolve_left h.source
  rw [source_eq] at s
  exact ⟨s.2.1,s.2.2⟩

/-- A copy of nonempty shape is assigned at equal length only. -/
theorem assigned_iff (hr : SmallRoot g r) (floor : Floors r S lo hi)
    (K : κ → GapStep.Copy b.code) {a : κ} (h : (K a).shape ≠ []) :
    (ofPaths hr floor b K).prices.Assigned p a ↔ Whole p ∧ Wider (K a).shape p :=
  or_iff_right h

/-! ### The floor after every step -/

/-- The integers of the steps, multiplied without rounding. -/
def word (lo hi : ℕ) : Code → List ℕ → ℕ
  | _, [] => 1
  | p, k::ks => (if 1 ≤ width p (k+1) then hi else lo) * word lo hi (erase k p) ks

/-- One floor at the end is never below the floors after every step. -/
theorem floors_le_once (S lo hi : ℕ) : ∀ (ks : List ℕ) (x : ℕ) (p : Code),
    floors S lo hi x p ks * S^ks.length ≤ x * word lo hi p ks
  | [], x, p => by simp [floors,word]
  | k::ks, x, p => by
    rw [floors,word,List.length_cons,pow_succ,← Nat.mul_assoc]
    generalize (if 1 ≤ width p (k+1) then hi else lo) = F
    refine (Nat.mul_le_mul_right S (floors_le_once S lo hi ks (x*F/S) (erase k p))).trans ?_
    calc x*F/S * word lo hi (erase k p) ks * S
        = x*F/S * S * word lo hi (erase k p) ks := Nat.mul_right_comm _ _ _
      _ ≤ x*F * word lo hi (erase k p) ks := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = x * (F * word lo hi (erase k p) ks) := Nat.mul_assoc _ _ _

/-- If both step integers are at least the positive scale, no amount is lost below its start. -/
theorem le_floors (scale : 0 < S) (one : S ≤ lo ∧ S ≤ hi) : ∀ (ks : List ℕ) (x : ℕ) (p : Code),
    x ≤ floors S lo hi x p ks
  | [], _, _ => le_rfl
  | k::ks, x, p => by
    rw [floors]
    refine le_trans ?_ (le_floors scale one ks _ _)
    rw [Nat.le_div_iff_mul_le scale]
    refine Nat.mul_le_mul_left x ?_
    split
    · exact one.2
    · exact one.1

/-- A positive source budget stays positive when both step integers are at least the scale. -/
theorem ofPaths_pos (hr : SmallRoot g r) (floor : Floors r S lo hi) (one : S ≤ lo ∧ S ≤ hi)
    (K : κ → GapStep.Copy b.code) {a : κ} (pos : 0 < b.budget (K a).index) :
    0 < (ofPaths hr floor b K).prices.budget a := by
  rw [ofPaths_budget]
  have hS : (0:ℝ) < S := Nat.cast_pos.mpr floor.scale
  exact mul_pos (div_pos (Nat.cast_pos.mpr
    (floor.scale.trans_le (le_floors floor.scale one _ _ _))) hS) pos

end
end Domino.Checker.Direct.Cuts.Jump.Prices

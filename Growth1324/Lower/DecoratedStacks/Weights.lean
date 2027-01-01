module

public import Growth1324.Lower.DecoratedStacks.Series
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The unique initial join pays for one copy of the top tree count.
After normalization each exterior join contributes a factor of one. -/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps
noncomputable section
variable {r p : ℝ} {F G : Forest} {H : ℕ} {s : Bits}

def B (r : ℝ) (F : Forest) : ℝ := r ^ (2 * size F) / (1-r) ^ (2 * F.length)

def V (r : ℝ) (F G : Forest) (s : Bits) := weight (w r) F G s

theorem w_pos (hr : r < 1) : 0 < w r := inv_pos.mpr (sub_pos.mpr hr)

theorem B_eq (r : ℝ) (F : Forest) : B r F = r ^ (2 * size F) * (w r ^ F.length)^2 := by
  rw [B, w, div_eq_mul_inv, ← inv_pow, mul_comm 2 F.length, ← pow_mul]

theorem B_pos (hr : 0 < r) (hr' : r < 1) (F : Forest) : 0 < B r F :=
  div_pos (pow_pos hr _) (pow_pos (sub_pos.mpr hr') _)

theorem V_eq (hr : r < 1) (j : Join F G s) : V r F G s = (1-r) ^ gaps F G s := by
  rw [V, weight_eq (w_pos hr) j, w, one_div, inv_inv]

theorem V_pos (hr : r < 1) (j : Join F G s) : 0 < V r F G s := by
  rw [V_eq hr j]
  exact pow_pos (sub_pos.mpr hr) _

theorem V_antitone (j : Join F G s) (le : r ≤ p) (hp : p < 1) : V p F G s ≤ V r F G s := by
  rw [V_eq hp j, V_eq (le.trans_lt hp) j]
  exact pow_le_pow_left₀ (sub_pos.mpr hp).le (sub_le_sub_left le 1) _

theorem V_exterior (hr : r < 1) (j : Join F G s) (e : F = [] ∨ G = []) : V r F G s = 1 :=
  weight_one_side (w_pos hr) j e

def initial (F : Forest) : Shuffle [] F :=
  ⟨List.replicate (size F) false, legal_one_side (right_join.mpr rfl) (.inl rfl)⟩

def finalJoin (F : Forest) : Shuffle F [] :=
  ⟨List.replicate (size F) true, legal_one_side (left_join.mpr rfl) (.inr rfl)⟩

theorem initial_unique (u : Shuffle [] F) : u = initial F :=
  Subtype.ext (right_join.mp (join_iff.mpr u.property.1))

theorem final_unique (u : Shuffle F []) : u = finalJoin F :=
  Subtype.ext (left_join.mp (join_iff.mpr u.property.1))

theorem initial_k (F : Forest) : k [] F (initial F).val = F.length := by
  have j := join_iff.mpr (initial F).property.1
  simpa only [gaps_one_side j (.inl rfl), add_zero, List.length_nil, zero_add] using k_add_gaps j

def cover (c : Chain H F) : Stack H := .step (initial F) c

/-- Split off the first exterior join without losing any choice. -/
def byTop (H : ℕ) : (Σ F : Forest, Chain H F) ≃ Stack H where
  toFun a := cover a.2
  invFun
    | .step _ t => ⟨_, t⟩
  left_inv _ := rfl
  right_inv c := by
    cases c with
    | step u t => rw [initial_unique u]; rfl

def pay (r : ℝ) (c : Chain H F) := reward r (cover c)

theorem pay_eq (r : ℝ) (c : Chain H F) :
    pay r c = r ^ (2*N c) * (w r ^ F.length * w r ^ d c) := by
  rw [pay, cover, reward, N, d, initial_k, pow_add, show size [] = 0 from rfl, zero_add]

theorem pay_last (r : ℝ) : pay r .last = 1 := by simp [pay_eq, N, d]

theorem pay_pos (hr : 0 < r) (hr' : r < 1) (c : Chain H F) : 0 < pay r c :=
  mul_pos (pow_pos hr _) (pow_pos (w_pos hr') _)

theorem pay_step (hr : r < 1) (u : Shuffle F G) (t : Chain H G) :
    pay r (.step u t) = B r F * (V r F G u.val * pay r t) := by
  rw [pay_eq, N, d, Nat.mul_add, pow_add, pow_add (w r) (k F G u.val), B_eq,
    V, weight, pay_eq]
  have hw := w_pos hr
  field_simp

def factors (r : ℝ) : {H : ℕ} → {F : Forest} → Chain H F → ℝ
  | _, _, .last => 1
  | _, F, .step (G := G) u t => B r F * (V r F G u.val * factors r t)

theorem pay_factors (hr : r < 1) (c : Chain H F) : pay r c = factors r c := by
  induction c with
  | last => exact pay_last r
  | step u t ih => rw [pay_step hr, ih, factors]

theorem reward_factors (hr : r < 1) (c : Stack H) :
    reward r c = factors r ((byTop H).symm c).2 := by
  rw [← pay_factors hr]
  exact congrArg (reward r) ((byTop H).apply_symm_apply c).symm

theorem height_zero (c : Stack 0) : c = cover .last ∧ reward r c = 1 := by
  cases c with
  | step u t =>
    cases t
    rw [initial_unique u]
    exact ⟨rfl, pay_last r⟩

theorem one_chain (c : Chain 1 F) : c = .step (finalJoin F) .last := by
  cases c with
  | step u t =>
    cases t
    rw [final_unique u]

theorem pay_one (hr : r < 1) (c : Chain 1 F) : pay r c = B r F := by
  rw [one_chain c, pay_step hr, V_exterior hr (join_iff.mpr (finalJoin F).property.1) (.inr rfl),
    pay_last, one_mul, mul_one]

end
end Growth1324.Lower.DecoratedStacks

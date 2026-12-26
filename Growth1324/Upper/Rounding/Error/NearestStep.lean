import Growth1324.Upper.Rounding.Error.Contraction

/-! Local integer rules for reserve and free continuation values. -/
noncomputable section
namespace Folded.Error
open Contour Signed
variable {n : ℕ} (e : Site ≃ Fin n) (b : Scan.Bias) (a : State → ℕ)

/-- Require the strict parser guard separately from the inclusive contraction estimate. -/
def Parsed : Prop := ∀ s, (b.q s : ℝ) = (a s : ℝ) / 2^30 ∧ 4*a s < 3*Packed.Q

theorem parsed_weight (h : Parsed b a) (s : State) : Weight (b.q s) (a s) := by
  refine ⟨(h s).1, ?_⟩
  rw [(h s).1]
  have hz : 4 * (a s : ℝ) < 3 * 2^30 := by exact_mod_cast (h s).2
  linarith only [hz]

/-- A fixed open copies the close. Other rows perform a single signed nearest update. -/
def Rule (fixed : Prop) (w : ℕ) (up close out : ℤ) : Prop :=
  (fixed → out = close) ∧
  (¬ fixed → out = Packed.rd 30 .nearest (Packed.mix w up close))

def Eight (F : Reserve n → ℤ) (U : Fin 8 → State → ℤ) : Prop :=
  ∀ r s, Rule (r = 7 ∧ advance s = s) (a s) (U (Floor.inc r) (advance s))
    (takeClose (fun t => F (t,e (finish s))) r) (U r s)

theorem close_err (x : Vec (Fin 8)) (y : Fin 8 → ℤ)
    (h : ∀ r, err (x r) (y r) ≤ 9/16) (r : Fin 8) :
    err (takeClose x r) (takeClose y r) ≤ 9/16 := by
  unfold takeClose
  cases Floor.dec r with
  | none => norm_num [err]
  | some t => exact h t

/-- The open error at an arbitrary interior node, including the killed and saturated cases. -/
theorem eight_error {F : Reserve n → ℤ} {U : Fin 8 → State → ℤ} (X : Vec (Reserve n))
    (hw : ∀ s, Weight (b.q s) (a s)) (hu : Eight e a F U)
    (hf : ∀ i, err (X i) (F i) ≤ 9/16) (r : Fin 8) (s : State) :
    err (run e b X r s) (U r s) ≤ 41/16 := by
  refine contraction (Scan.reserveMachine e b).up
    (fun z => err (run e b X z.1 z.2) (U z.1 z.2)) (fun z => b.q z.2)
    (fun z => by exact_mod_cast b.lo z.2) (fun z => (hw z.2).2) ?_ (r,s)
    (Scan.combined e b (r,s))
  rintro ⟨t,j⟩
  dsimp only
  by_cases h : t = 7 ∧ advance j = j
  · left
    obtain ⟨rfl,hj⟩ := h
    rw [loop_copy e b X j hj, (hu 7 j).1 ⟨rfl,hj⟩, top_close]
    exact hf _
  right
  rw [recurrence, (hu t j).2 h]
  exact local_step (hw j) (by exact_mod_cast b.lo j) _ _ _ _
    (close_err _ _ (fun l => hf (l,e (finish j))) t)

/-- Only the top reserve is needed for the unshifted free path. -/
def Free (F : Fin n → ℤ) (U : State → ℤ) : Prop :=
  ∀ s, Rule (advance s = s) (a s) (U (advance s)) (F (e (finish s))) (U s)

theorem free_error {F : Fin n → ℤ} {U : State → ℤ} (X : Vec (Fin n))
    (hw : ∀ s, Weight (b.q s) (a s)) (hu : Free e a F U)
    (hf : ∀ i, err (X i) (F i) ≤ 9/16) (i : Fin n) :
    err (token (Scan.G e b) X i) (U (Scan.init e i)) ≤ 41/16 := by
  let Y : Vec (Reserve n) := fun z => X z.2
  change err (token (Scan.G e b) (fun j => Y (7,j)) i) _ ≤ _
  rw [← top_free e b Y, ← boundary]
  refine contraction advance (fun s => err (run e b Y 7 s) (U s))
    (fun s => b.q s) (fun s => by exact_mod_cast b.lo s) (fun s => (hw s).2)
    ?_ _ (stable _)
  intro j
  by_cases h : advance j = j
  · left
    rw [loop_copy e b Y j h, (hu j).1 h]
    exact hf _
  right
  rw [recurrence, (hu j).2 h, top_close]
  exact local_step (hw j) (by exact_mod_cast b.lo j) _ _ _ _ (hf _)

end Folded.Error

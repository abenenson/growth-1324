import Growth1324.Upper.Rounding.Error.FieldReadback

/-! Lower slack from local ceiling guards when the scan is fixed after ten opens at each entry. -/
noncomputable section
namespace Folded.Error
open ScanToken Signed.Gap.RealGap

variable {S I : Type} (M : Machine S I) (V : Vec I) (Y : I → ℤ) (U : S → ℤ)

/-- Exact pre-shift numerator at a slack field. -/
def Ceiling (v : ℝ) (y : ℤ) : Prop :=
  ∃ (t : ℕ) (p : ℤ), (p : ℝ) / 2^t = 2^50 * v ∧ y = Packed.rd t .up p

theorem encloses {v : ℝ} {y : ℤ} (h : Ceiling v y) :
    units (y-1) ≤ v ∧ v ≤ units y := by
  obtain ⟨t,p,he,rfl⟩ := h
  have hd : (0:ℝ) < 2^t := pow_pos (by norm_num) _
  have hl : (Packed.rd t .up p : ℝ) * 2^t - 2^t < p := by
    exact_mod_cast (Packed.ceil_spec t p).1
  have hh : (p : ℝ) ≤ (Packed.rd t .up p : ℝ) * 2^t := by
    exact_mod_cast (Packed.ceil_spec t p).2
  have lo : (Packed.rd t .up p : ℝ) - 1 ≤ (p : ℝ)/2^t :=
    (le_div_iff₀ hd).mpr (by linarith only [hl])
  have hi := (div_le_iff₀ hd).mpr hh
  rw [he] at lo hi
  norm_num [units]
  constructor <;> linarith only [lo,hi]

def closeInt (s : S) : ℤ := (M.dest s).elim 0 Y

/-- Exact copy on a loop. Else the ceiling is taken on the integer mixture. -/
def Upper (a : S → ℕ) : Prop :=
  ∀ s, (M.up s = s → U s = closeInt M Y s) ∧
    (M.up s ≠ s → U s =
      Packed.rd 30 .up (Packed.mix (a s) (U (M.up s)) (closeInt M Y s)))

theorem ceiling_mix {q : ℝ} {a : ℕ} (h : Weight q a) (u v : ℤ) :
    q * units u + (1-q) * units v ≤ units (Packed.rd 30 .up (Packed.mix a u v)) := by
  have ha : (a : ℝ) ≤ 1073741824 := by linarith only [h.1,h.2]
  have hq : a ≤ Packed.Q := by norm_num [Packed.Q]; exact_mod_cast ha
  have h₁ : (Packed.mix a u v : ℝ) ≤
      (Packed.rd 30 .up (Packed.mix a u v) : ℝ) * 2^30 := by
    exact_mod_cast (Packed.ceil_spec 30 (Packed.mix a u v)).2
  have eq : (Packed.mix a u v : ℝ) =
      (a : ℝ) * u + (2^30-(a : ℝ)) * v := by
    unfold Packed.mix
    push_cast [Nat.cast_sub hq]
    norm_num [Packed.Q]
  rw [eq] at h₁
  rw [h.1]
  unfold units
  linarith only [h₁]

theorem upper_run (a : S → ℕ) (hw : ∀ s, Weight (M.q s) (a s))
    (hc : ∀ i, Ceiling (V i) (Y i)) (hu : Upper M Y U a)
    (s : S) (n : ℕ) (fixed : Stable M n s) :
    row V (edges M n s) ≤ units (U s) := by
  have close (z : S) : pay V (M.dest z) ≤ units (closeInt M Y z) := by
    unfold closeInt pay
    cases M.dest z with
    | none => norm_num [units]
    | some i => exact (encloses (hc i)).2
  induction n generalizing s with
  | zero =>
    rw [edges, putRow, (hu s).1 fixed]
    simpa [row] using close s
  | succ n ih =>
    rw [ScanToken.recurrence]
    have lo : 0 ≤ (M.q s : ℝ) := by exact_mod_cast M.lo s
    have hi : 0 ≤ 1-(M.q s : ℝ) := by linarith only [(hw s).2]
    refine (add_le_add (mul_le_mul_of_nonneg_left (close s) hi)
      (mul_le_mul_of_nonneg_left (ih (M.up s) fixed) lo)).trans ?_
    rw [add_comm]
    by_cases h : M.up s = s
    · rw [h, (hu s).1 h]
      exact le_of_eq (by ring)
    rw [(hu s).2 h]
    exact ceiling_mix (hw s) _ _

/-- Integer slack at the boundary. -/
def rawSlack (y u : ℤ) := y - 1 - Packed.rd 30 .up ((Packed.base 30 - 424128020)*u)

/-- The remaining checks bind V, the probability numerators and the local ceiling operations.
Use the combined reserve or the free machine, with its actual entry map. -/
theorem lower_slack (a : S → ℕ) (hw : ∀ s, Weight (M.q s) (a s))
    (hc : ∀ i, Ceiling (V i) (Y i)) (hu : Upper M Y U a)
    (enter : I → S) (fixed : ∀ i, Stable M 10 (enter i)) (i : I) :
    units (rawSlack (Y i) (U (enter i))) ≤
      slack alpha (fun j => edges M 10 (enter j)) V i := by
  have h₁ := (encloses (hc i)).1
  have h₂ := upper_run M V Y U a hw hc hu (enter i) 10 (fixed i)
  let p := (Packed.base 30 - 424128020)*U (enter i)
  have h₃ : (p : ℝ) ≤ (Packed.rd 30 .up p : ℝ) * 2^30 := by
    exact_mod_cast (Packed.ceil_spec 30 p).2
  have eq : (p : ℝ) = (2^30-424128020)*(U (enter i) : ℝ) := by
    norm_num [p, Packed.base]
  rw [eq] at h₃
  change units (Y i - 1 - Packed.rd 30 .up p) ≤
    V i - (1-(alpha : ℝ)) * row V (edges M 10 (enter i))
  norm_num [units, alpha] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

end Folded.Error

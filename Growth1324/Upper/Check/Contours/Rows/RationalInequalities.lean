import Growth1324.Upper.Check.Contours.Rows.NaturalComparisons

/-! The accepted integer rows discharge the original rational interface. -/
namespace ContourBinding
open Contour Folded.Order RootBinding Packed

variable {B : Book} {T : Tree} (ok : accept B T = true)
include ok

theorem base_pos : 0 < B.g (enter start) := by
  exact (fields ok (enter start)).2.1

theorem unit : g B T [] = 1 := by
  change g B T (enter start).val = 1
  rw [gauge ok]
  exact div_self (Nat.cast_ne_zero.mpr (base_pos ok).ne')

theorem positive (i : State) : 0 < g B T i.val := by
  rw [gauge ok]
  exact div_pos (Nat.cast_pos.mpr (fields ok i).2.1) (Nat.cast_pos.mpr (base_pos ok))

theorem closing (i : State) (ne : i.val ≠ []) :
    g B T (C i.val) ≤ (1 - (bias ok).q i) * g B T i.val := by
  change g B T (enter (finish i)).val ≤ _
  rw [gauge ok,gauge ok]
  exact (close_iff (base_pos ok) (strict ok i) _ _).mp
    ((fields ok i).2.2.2.1.resolve_left ne)

theorem ordinary (i : State) (e : Charge.expire i.val = none) :
    y * Charge.val (H B) (O i.val) * g B T (O i.val) ≤
    (bias ok).q i * Charge.val (H B) i.val * g B T i.val := by
  have b := (fields ok i).2.2.2.2
  rw [branch,expired ok,e,Option.map_none] at b
  change y * Charge.val (H B) (advance i).val * g B T (advance i).val ≤ _
  rw [gauge ok,gauge ok,value ok,value ok]
  exact (plain_iff (base_pos ok) _ _ _ _ _).mp b

theorem expiring (i : State) (w : Word) (e : Charge.expire i.val = some w) :
    y * H B (bits w) * Charge.val (H B) (O i.val) * g B T (O i.val) ≤
      Charge.c (bias ok) * (bias ok).q i * Charge.val (H B) i.val * g B T i.val := by
  have b := (fields ok i).2.2.2.2
  simp only [branch,expired ok,e,Option.map_some,Bool.and_eq_true,decide_eq_true_eq] at b
  change y * H B (bits w) * Charge.val (H B) (advance i).val * g B T (advance i).val ≤ _
  rw [gauge ok,gauge ok,value ok,value ok]
  exact (lapse_iff (base_pos ok) (strict ok (enter start)) _ _ _ _ _ _).mp
    b.2

theorem tests : Charge.Tests (bias ok) (H B) (g B T) y := by
  exact ⟨constants.2.2.1,unit ok,positive ok,closing ok,ordinary ok,expiring ok⟩

theorem price_unit : H B [] = 1 := by
  rw [H,(accepted ok).2.2.1]
  norm_num [U]

theorem price_here (i : State) : 0 < H B (current i.val) := by
  rw [H,current_eq,← ((keys_iff B i).mp (fields ok i).1).2]
  exact div_pos (Nat.cast_pos.mpr (fields ok i).2.2.1) (by norm_num [U])

theorem price_due (i : State) {w : Word} (e : Charge.expire i.val = some w) :
    0 < H B (bits w) := by
  have b := (fields ok i).2.2.2.2
  simp only [branch,expired ok,e,Option.map_some,Bool.and_eq_true,decide_eq_true_eq] at b
  have h : 0 < B.H (bits w) := b.1
  exact div_pos (Nat.cast_pos.mpr h) (by norm_num [U])

end ContourBinding

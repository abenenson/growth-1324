import Growth1324.Upper.Rounding.Order.OrderedLift
import Growth1324.Upper.Rounding.Order.BoundaryTree
import Growth1324.Upper.Check.Contours.Rows.ContourBound

/-! Ordering, routing and rejection tests on the actual checker. -/
noncomputable section
namespace Folded.Order
open Contour Error Signed Packed

variable {T : Tree} {B : Book}

theorem missing (s : State) (absent : s ∉ order T) : check B T ≠ true := by
  exact fun h => absent (cover h s)

theorem duplicate (s : State) (a d : List State)
    (split : order T = a ++ s :: d) (again : s ∈ d) : check B T ≠ true := by
  intro h
  have nd := unique h
  rw [split] at nd
  exact (List.nodup_cons.mp nd.of_append_right).1 again

theorem wrong_root (bad : T.root ≠ ao) : check B T ≠ true := by
  exact fun h => bad (unpack h).1.1

theorem wrong_parent {s p : State} (x : Literal) (c t : Forest) (bad : advance s ≠ p) :
    valid B p (.cons s x c t) ≠ true := by
  exact fun ok => bad ((cons_valid ..).mp ok).1.1

theorem wrong_layout (s p : State) (x : Literal) (c t : Forest)
    (bad : x.layout = [0,1,2,3,4,5,6]) : valid B p (.cons s x c t) ≠ true := by
  intro ok
  rw [((cons_valid ..).mp ok).1.2.2] at bad
  exact (by decide : ([0,1,2,3,4,5,7] : List (Fin 8)) ≠ [0,1,2,3,4,5,6]) bad

theorem wrong_copy (s : State) (x p c d : Literal)
    (hx : (s,x,p) ∈ passed T) (hc : (enter (finish s),c,d) ∈ passed T)
    (bad : x.gc ≠ c.g ∨ c.here ≠ some (closeRow B x)) : check B T ≠ true := by
  intro h
  have cp := copies h hx hc
  exact bad.elim (fun ne => ne cp.2.1) (fun ne => ne cp.2.2.1)

theorem missing_feature (i : Site) (h : check B T = true) (bad : (B.phi i).length ≠ 26) :
    format B T ≠ true := by
  exact fun hf => bad (rows h hf i).1

variable {n : ℕ} (P : Plan) (e : Site ≃ Fin n) {l : ℕ} {m : Mode}

theorem wrong_last_digit (h : check B T = true) (F : Reserve n → ℤ) (s : State)
    (distinct : Y8 e F s 6 ≠ Y8 e F s 7)
    (bad : digit P (P.close s (expected B s)) (P.w*6+l) = Y8 e F s 6) :
    channel8 P e B T l m F ≠ true := by
  intro ok
  unfold channel8 at ok
  have hit := (of_decide_eq_true ok).2.2.2 s (cover h s) ⟨6,by decide⟩
  exact distinct (bad.symm.trans hit)

theorem wrong_loop (F : Reserve n → ℤ)
    (bad : digit P P.root (index P l 7) ≠ Y8 e F ao 7) :
    channel8 P e B T l m F ≠ true := by
  intro ok
  unfold channel8 at ok
  exact bad ((of_decide_eq_true ok).2.2.1 7)

theorem wrong_free_loop (F : Fin n → ℤ) (bad : digit P P.root l ≠ F (e (finish ao))) :
    channel1 P e B T l m F ≠ true := by
  intro ok
  unfold channel1 at ok
  exact bad (of_decide_eq_true ok).2.2.1

theorem wrong_mode (F : Reserve n → ℤ) (r : Fin 8) (bad : P.modes (index P l r) ≠ m) :
    channel8 P e B T l m F ≠ true := by
  intro ok
  unfold channel8 at ok
  exact bad ((of_decide_eq_true ok).2.1 r)

variable {b : Scan.Bias} (h : check B T = true) (hw : Parsed b B.q) (room : Room8 P B)
    {F : Reserve n → ℤ} (test : channel8 P e B T l m F = true)

include hw room test

theorem killed (s : State) :
    out8 P h l 0 s = rd 30 m ((B.q s : ℤ) * out8 P h l 1 (advance s)) := by
  have eq := (route8 P e h hw room test 0 s).2 (fun h0 => (by decide : (0 : Fin 8) ≠ 7) h0.1)
  rw [zero_close, mix, mul_zero, add_zero] at eq
  exact eq

theorem saturated (s : State) (ne : s ≠ ao) :
    out8 P h l 7 s = rd 30 m (mix (B.q s) (out8 P h l 7 (advance s)) (Y8 e F s 7)) := by
  exact (route8 P e h hw room test 7 s).2 (fun hh => ne ((fixed_iff s).mp hh.2))

theorem fixed_copy : out8 P h l 7 ao = Y8 e F ao 7 := by
  exact (route8 P e h hw room test 7 ao).1 ⟨rfl,(fixed_iff _).mpr rfl⟩

omit hw room test in
theorem rounding_constants (t : ℕ) :
    Packed.delta t .nearest = Packed.base t / 2 ∧
    alpha = 424128020 / 2^30 ∧ (605:ℝ)/1000 < 1-(alpha : ℝ) := by
  exact ⟨rfl,rfl,actual_alpha.1⟩

end Folded.Order

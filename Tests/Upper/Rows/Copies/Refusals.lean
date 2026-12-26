import Growth1324.Upper.Check.Rows.Copies.CopyReceipt

open Packed BlockZ Coefficient
namespace CopyZ

def attack (t : ℕ) : Packed.Vec :=
  fun i => if i = 0 then base (t+1) else -(base (t+1)^2 - base (t+1) + 1)

theorem collision (t : ℕ) :
    pack (t+1) 4 (mirror 2 (attack t)) = 0 ∧ 0 < squares 2 (attack t) := by
  constructor
  · let B := base (t+1)
    let C := -(B^2 - B + 1)
    change B + B * (C + B * (C + B * (B + B * 0))) = 0
    unfold C
    ring
  change 0 < 0 + base (t+1)*base (t+1) + attack t 1 * attack t 1
  have h := base_pos (t+1)
  exact add_pos_of_pos_of_nonneg (by rw [zero_add]; exact mul_pos h h) (mul_self_nonneg _)

theorem forged (t : ℕ) :
    squareTest t 2 (pack (t+1) 4 (mirror 2 (attack t))) 0 = true ∧
    ¬ squares 2 (attack t) ≤ 0 := by
  obtain ⟨p,s⟩ := collision t
  refine ⟨?_,not_le.mpr s⟩
  rw [p]
  have z : (0 : ℤ) = pack (t+1) (2*2) (mirror 2 (fun _ => 0)) := by
    rw [show mirror 2 (fun _ => 0) = (fun _ => 0) by funext i; simp [mirror],pack_zero]
  have u : room t 2 0 0 = true := by simp [room]
  rw [ms z (by simp) u]
  simp [squares,total]

theorem noRoom (t b : ℕ) (h : (attack t 0).natAbs ≤ b) : room t 2 b 0 ≠ true := by
  intro ok
  have u := (of_decide_eq_true ok).1
  have le : 2^(t+1) ≤ b := by simpa [attack,base] using h
  have pos := Nat.two_pow_pos t
  rw [pow_succ] at le
  have := Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  omega

variable {m : ℕ} (D : Layout m) (v : FreeRound.Vec) (G : ℤ)

theorem guardReject (h : ready D = true) (g : fits D v = true)
    (bad : q D G < squares m (imageZ D v)) : norm D v G ≠ true := by
  intro ok
  simp only [norm,valid,Bool.and_eq_true] at ok
  exact bad.not_ge ((ms (packedEq D v h) (bounded D v h g) ok.1.2).mp ok.2)

theorem missingColumn (j : Field) (outside : ∀ l, D.pick l ≠ j)
    (i : Fin m) (bad : D.H i j ≠ 0) : ready D ≠ true := by
  intro h
  have a := (Bool.and_eq_true_iff.mp h).1
  unfold absent at a
  rw [decide_eq_true_eq] at a
  exact bad (a j outside i)

theorem staleWord (j : Fin D.k) (bad : D.C j ≠ column D j) : ready D ≠ true := by
  intro h
  exact bad ((of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).1 j)

theorem overCap (j : Fin D.k) (bad : D.cap j < |v (D.pick j)|) : fits D v ≠ true := by
  unfold fits
  rw [Ne,decide_eq_true_eq]
  exact fun h => bad.not_ge (h j)

theorem guardSign (bad : G < 0 ∨ base D.beta ≤ G) : norm D v G ≠ true := by
  simp only [Ne,norm,valid,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem roomStrict (bad : 2^D.t ≤ 3*m*(D.b*D.b) ∨
    2^D.t ≤ 2*(q D G).natAbs + 2*m*(D.b*D.b)) : norm D v G ≠ true := by
  simp only [Ne,norm,valid,Bool.and_eq_true,room,decide_eq_true_eq]
  omega

theorem emptyNorm (E : Layout 0) :
    norm E v G = true ↔
    (0 ≤ G ∧ G < base E.beta) ∧ room E.t 0 E.b (q E G) = true := by
  have u : 0 ≤ q E G := sq_nonneg _
  simp [norm,valid,squareTest,u]

theorem emptySupport (h : D.k = 0) (ok : ready D = true) (i : Fin m) (j : Field) :
    D.H i j = 0 := by
  by_contra bad
  exact missingColumn D j (by intro l; have := l.isLt; omega) i bad ok

end CopyZ

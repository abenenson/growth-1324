module

public import Growth1324.Lower.Finite.Pages.Tiers.ExponentialBanks

/-! # Precise cross products at orders one, three and five

All three acceptors use the same two reads and the same two outer
products. They are written over the natural numbers because the
kernel reduces those operations directly. The signed deficits are
proved equal to them below and are used for controls and diagnosis
only.
-/
@[expose] public section
namespace Domino.Tier
open Set

/-- The score unit. A shifted score `s` stands for `s/tick - 32`. -/
def tick : ℕ := 10000000000000000
def span : ℕ := 39062500000000

theorem span_tick : 256*span = tick := by decide

def even3 (m : ℕ) := tick*(120*(tick*tick) + 12*(m*m))
def odd3 (m : ℕ) := m*(60*(tick*tick) + m*m)
def even5 (m : ℕ) :=
  tick*(30240*(tick*tick)^2 + 3360*(tick*tick)*(m*m) + 30*(m*m)^2)
def odd5 (m : ℕ) := m*(15120*(tick*tick)^2 + 420*(tick*tick)*(m*m) + (m*m)^2)

/-- Three nested tests of `Y * exp (m/tick) ≤ X`. Later orders are reached
only when all earlier ones fail. -/
def stages (X Y m : ℕ) : Bool :=
  Nat.ble (Y*(2*tick+m)) (X*(2*tick-m)) ||
  once (even3 m) (fun e ↦ once (odd3 m) fun o ↦ Nat.ble (Y*(e+o)) (X*(e-o))) ||
  once (even5 m) (fun e ↦ once (odd5 m) fun o ↦ Nat.ble (Y*(e+o)) (X*(e-o)))

/-- Two directed reads. `L` is the available supply and `M` the cost coefficient, both natural numbers. -/
def precise (t : Wide) (L M s : ℕ) : Bool :=
  Nat.ble s (64*tick) &&
  once (s % tick) fun r ↦ once (r % span) fun m ↦
    once (L * 2^(2*t.n)) fun X ↦
      once (M * (t.coarse (s/tick) * t.fine (r/span))) fun Y ↦ stages X Y m

theorem odd3_lt {m : ℕ} (hm : m < tick) : odd3 m < even3 m := by
  have ht : 0 < tick := (Nat.zero_le _).trans_lt hm
  have h : 60*(tick*tick) + m*m < 120*(tick*tick) + 12*(m*m) := by
    have := Nat.mul_pos ht ht
    omega
  exact (Nat.mul_le_mul_right _ hm.le).trans_lt (Nat.mul_lt_mul_of_pos_left h ht)

theorem odd5_lt {m : ℕ} (hm : m < tick) : odd5 m < even5 m := by
  have ht : 0 < tick := (Nat.zero_le _).trans_lt hm
  have h : 15120*(tick*tick)^2 + 420*(tick*tick)*(m*m) + (m*m)^2 <
      30240*(tick*tick)^2 + 3360*(tick*tick)*(m*m) + 30*(m*m)^2 := by
    have p : 0 < (tick*tick)^2 := pow_pos (Nat.mul_pos ht ht) 2
    have q : 420*(tick*tick)*(m*m) ≤ 3360*(tick*tick)*(m*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  exact (Nat.mul_le_mul_right _ hm.le).trans_lt (Nat.mul_lt_mul_of_pos_left h ht)

section Real
noncomputable section

private theorem ratio_pass {Y X p q e : ℝ} (hq : 0 < q) (hY : 0 ≤ Y) (bound : q*e ≤ p)
    (test : Y*p ≤ X*q) : Y*e ≤ X := by
  apply le_of_mul_le_mul_right _ hq
  calc
    Y*e*q = Y*(q*e) := by ring
    _ ≤ Y*p := mul_le_mul_of_nonneg_left bound hY
    _ ≤ X*q := test

theorem tick_pos : (0:ℝ) < tick := by norm_num [tick]

/-- For `m < tick`, a successful stage proves the real comparison at the residual. -/
theorem stages_sound {X Y m : ℕ} (hm : m < tick) (ok : stages X Y m = true) :
    (Y:ℝ) * Real.exp ((m:ℝ)/tick) ≤ X := by
  have hD := tick_pos
  have hY : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  obtain ⟨u,hu,ue⟩ : ∃ u ∈ Icc (0:ℝ) 1, (m:ℝ)/tick = u :=
    ⟨_,⟨by positivity,(div_le_one hD).mpr (by exact_mod_cast hm.le)⟩,rfl⟩
  have mu : (m:ℝ) = u*tick := by rw [← ue, div_mul_cancel₀ _ hD.ne']
  rw [ue]
  simp only [stages, Bool.or_eq_true, once_eq] at ok
  rcases ok with (a|b)|c
  · have k := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true a)
    push_cast [Nat.cast_sub (show m ≤ 2*tick by omega)] at k
    have p : (0:ℝ) < 2*tick-m := by
      have : (m:ℝ) < tick := by exact_mod_cast hm
      linarith
    refine ratio_pass p hY ?_ k
    calc
      (2*tick-m : ℝ) * Real.exp u = tick*((2-u) * Real.exp u) := by rw [mu]; ring
      _ ≤ tick*(2+u) := mul_le_mul_of_nonneg_left (upper1 hu) hD.le
      _ = _ := by rw [mu]; ring
  · have lt := odd3_lt hm
    have k := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true b)
    push_cast [Nat.cast_sub lt.le] at k
    have p : (0:ℝ) < (even3 m:ℝ)-odd3 m := sub_pos.mpr (by exact_mod_cast lt)
    refine ratio_pass p hY ?_ k
    have e : (even3 m:ℝ) = tick^3*(120 + 12*u^2) := by
      unfold even3; push_cast; rw [mu]; ring
    have o : (odd3 m:ℝ) = tick^3*(60*u + u^3) := by
      unfold odd3; push_cast; rw [mu]; ring
    calc
      _ = (tick:ℝ)^3*((120 - 60*u + 12*u^2 - u^3) * Real.exp u) := by rw [e,o]; ring
      _ ≤ (tick:ℝ)^3*(120 + 60*u + 12*u^2 + u^3) :=
        mul_le_mul_of_nonneg_left (upper3 hu) (by positivity)
      _ = _ := by rw [e,o]; ring
  · have lt := odd5_lt hm
    have k := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true c)
    push_cast [Nat.cast_sub lt.le] at k
    have p : (0:ℝ) < (even5 m:ℝ)-odd5 m := sub_pos.mpr (by exact_mod_cast lt)
    refine ratio_pass p hY ?_ k
    have e : (even5 m:ℝ) = tick^5*(30240 + 3360*u^2 + 30*u^4) := by
      unfold even5; push_cast; rw [mu]; ring
    have o : (odd5 m:ℝ) = tick^5*(15120*u + 420*u^3 + u^5) := by
      unfold odd5; push_cast; rw [mu]; ring
    calc
      _ = (tick:ℝ)^5*((30240 - 15120*u + 3360*u^2 - 420*u^3 + 30*u^4 - u^5) *
          Real.exp u) := by rw [e,o]; ring
      _ ≤ (tick:ℝ)^5*(30240 + 15120*u + 3360*u^2 + 420*u^3 + 30*u^4 + u^5) :=
        mul_le_mul_of_nonneg_left (upper5 hu) (by positivity)
      _ = _ := by rw [e,o]; ring

/-- The shifted score is recovered exactly from the two indices and the residual. -/
theorem split_score {s : ℕ} (hs : s ≤ 64*tick) :
    s/tick ≤ 64 ∧ s%tick/span < 256 ∧ s%tick%span < tick ∧
      s = tick*(s/tick) + span*(s%tick/span) + s%tick%span := by
  unfold tick span at *
  omega

theorem split_exp {s a b m : ℕ} (eq : s = tick*a + span*b + m) :
    Real.exp ((s:ℝ)/tick - 32) =
      Real.exp ((a:ℝ)-32) * Real.exp ((b:ℝ)/256) * Real.exp ((m:ℝ)/tick) := by
  have hD := tick_pos.ne'
  have hp : (span:ℝ) ≠ 0 := by norm_num [span]
  have hs : (tick:ℝ) = 256*span := by exact_mod_cast span_tick.symm
  have hb : (b:ℝ)/256 = span*b/tick := by
    rw [hs, div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) hp)]
    ring
  rw [← Real.exp_add, ← Real.exp_add, hb]
  congr 1
  rw [eq]
  push_cast
  rw [add_div, add_div, mul_div_cancel_left₀ _ hD]
  ring

theorem reads_sound {t : Wide} (ht : t.Above) {L M s a b m : ℕ} (ha : a ≤ 64) (hb : b < 256)
    (eq : s = tick*a + span*b + m)
    (bound : ((M*(t.coarse a*t.fine b) : ℕ):ℝ) * Real.exp ((m:ℝ)/tick) ≤
      ((L*2^(2*t.n) : ℕ):ℝ)) :
    (M:ℝ) * Real.exp ((s:ℝ)/tick - 32) ≤ L := by
  have A : (2:ℝ)^t.n*Real.exp ((a:ℝ)-32) ≤ t.coarse a := ht.coarse a ha
  have F : (2:ℝ)^t.n*Real.exp ((b:ℝ)/256) ≤ t.fine b := ht.fine b hb
  have AF : (2:ℝ)^(2*t.n) * (Real.exp ((a:ℝ)-32) * Real.exp ((b:ℝ)/256)) ≤
      (t.coarse a:ℝ) * t.fine b := by
    rw [two_mul, pow_add]
    calc
      _ = (2:ℝ)^t.n*Real.exp ((a:ℝ)-32) * (2^t.n*Real.exp ((b:ℝ)/256)) := by ring
      _ ≤ _ := mul_le_mul A F (by positivity) (Nat.cast_nonneg _)
  push_cast at bound
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(2*t.n))
  calc
    (M:ℝ) * Real.exp ((s:ℝ)/tick - 32) * 2^(2*t.n) =
        M * (2^(2*t.n) * (Real.exp ((a:ℝ)-32) * Real.exp ((b:ℝ)/256))) *
          Real.exp ((m:ℝ)/tick) := by rw [split_exp eq]; ring
    _ ≤ M * ((t.coarse a:ℝ) * t.fine b) * Real.exp ((m:ℝ)/tick) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left AF (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    _ ≤ _ := bound

/-- Real meaning of the precise test. -/
theorem precise_sound {t : Wide} (ht : t.Above) {L M s : ℕ} (ok : precise t L M s = true) :
    (M:ℝ) * Real.exp ((s:ℝ)/tick - 32) ≤ L := by
  simp only [precise, Bool.and_eq_true, once_eq] at ok
  obtain ⟨ha,hb,hm,eq⟩ := split_score (Nat.le_of_ble_eq_true ok.1)
  exact reads_sound ht ha hb eq (stages_sound hm ok.2)

end
end Real

/-! ## Signed deficits

The recurrence over the integers. A positive deficit is
the exact amount by which a stage misses. Even entries are never acceptors. -/

def gapOf (X Y : ℤ) := X - Y
def deficit1 (X Y m : ℤ) := 2*m*Y - (2*tick-m)*gapOf X Y
def deficit2 (X Y m : ℤ) := 6*tick^2*deficit1 X Y m - tick*m^2*gapOf X Y
def deficit3 (X Y m : ℤ) := 10*deficit2 X Y m + m^2*deficit1 X Y m
def deficit4 (X Y m : ℤ) := 14*tick^2*deficit3 X Y m + m^2*deficit2 X Y m
def deficit5 (X Y m : ℤ) := 18*deficit4 X Y m + m^2*deficit3 X Y m

theorem deficit1_eq (X Y m : ℤ) :
    deficit1 X Y m = Y*(2*tick+m) - X*(2*tick-m) := by
  unfold deficit1 gapOf; ring

theorem deficit3_eq (X Y : ℤ) (m : ℕ) :
    deficit3 X Y m = Y*((even3 m:ℤ)+odd3 m) - X*((even3 m:ℤ)-odd3 m) := by
  unfold deficit3 deficit2 deficit1 gapOf even3 odd3; push_cast; ring

theorem deficit5_eq (X Y : ℤ) (m : ℕ) :
    deficit5 X Y m = Y*((even5 m:ℤ)+odd5 m) - X*((even5 m:ℤ)-odd5 m) := by
  unfold deficit5 deficit4 deficit3 deficit2 deficit1 gapOf even5 odd5; push_cast; ring

private theorem lift {X Y p q : ℕ} {P Q : ℤ} (hp : (p:ℤ) = P) (hq : (q:ℤ) = Q) :
    Y*p ≤ X*q ↔ (Y:ℤ)*P - X*Q ≤ 0 := by
  rw [← hp, ← hq, sub_nonpos, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]

/-- The natural test and the signed test agree on every legal residual. -/
theorem stages_iff {X Y m : ℕ} (hm : m < tick) :
    stages X Y m = true ↔
      deficit1 X Y m ≤ 0 ∨ deficit3 X Y m ≤ 0 ∨ deficit5 X Y m ≤ 0 := by
  have l3 := (odd3_lt hm).le
  have l5 := (odd5_lt hm).le
  rw [deficit1_eq, deficit3_eq, deficit5_eq]
  simp only [stages, once_eq, Bool.or_eq_true, Nat.ble_eq, or_assoc]
  exact or_congr (lift (by omega) (by omega))
    (or_congr (lift (by omega) (by omega)) (lift (by omega) (by omega)))

end Domino.Tier

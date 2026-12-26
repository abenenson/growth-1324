module

public import Growth1324.Lower.Check.RowsAtPlaces
public import Growth1324.Lower.Finite.Runs.BothHalves
public import Growth1324.Lower.Finite.Runs.StoredTables

/-! # The kept sums at the places of the menu

`name i` is the stored key of place `i`. The test reads a code from that key, checks that this code has that key, and
searches for the number under it. Two codes with one key are equal, so the number stands at the label itself.

`f i c` says what the number `c` at place `i` has to satisfy. For `RunSupply.stored` it is positive. `Stored.same` is for
a table of kept sums that is indexed by places: where the test finds its numbers, it agrees with the table by codes. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Rule

/-- The code `p` has key `x`, and the number under it passes. -/
noncomputable def codeQ (t : Bank) (f : ℕ → Bool) (x : ℕ) (p : Code) : Bool :=
  (Nat.ble p.length 18 && p.all (Nat.blt · 31)) && (Nat.beq (rawKey p) x &&
    Matched.force (mark p) fun k ↦ ask (t.seek k) f)

/-- The places `i, …, i+n-1`. -/
noncomputable def placesQ (t : Bank) (name : ℕ → ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) fun _ ih i ↦
    (Matched.force (name i) fun x ↦ codeQ t (f i) x (Ticks.unkey 19 x [])) && Matched.force (Nat.succ i) ih

/-- Each place from `a` on, `n` of them, has a number that passes under the code of its key. -/
def Stored (name : ℕ → ℕ) (w : Code → Option ℕ) (f : ℕ → ℕ → Bool) (a n : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a+n → ∃ p c, codeKey p = some (name i) ∧ w p = some c ∧ f i c = true

variable {t : Bank} {name : ℕ → ℕ} {w : Code → Option ℕ} {f : ℕ → ℕ → Bool} {a n m : ℕ}

theorem Stored.of (h : placesQ t name f n a = true) : Stored name t.rack.read f a n := by
  induction n generalizing a with
  | zero => intro i lo hi; omega
  | succ n ih =>
    change ((Matched.force (name a) fun x ↦ codeQ t (f a) x (Ticks.unkey 19 x [])) &&
      Matched.force (Nat.succ a) (placesQ t name f n)) = true at h
    rw [Bool.and_eq_true,force_eq,force_eq] at h
    intro i lo hi
    rcases lo.eq_or_lt with rfl|lt
    · have now := h.1
      rw [codeQ,force_eq] at now
      simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at now
      obtain ⟨⟨len,small⟩,key,go⟩ := now
      obtain ⟨c,hc,go⟩ := ask_eq go
      have lt (d : ℕ) (hd : d ∈ Ticks.unkey 19 (name a) []) : d < 31 := Nat.blt_eq.mp (List.all_eq_true.mp small d hd)
      refine ⟨_,c,?_,Bank.rack_read ⟨len,lt⟩ hc,go⟩
      have wide : (Ticks.unkey 19 (name a) []).all (Nat.blt · 32) = true :=
        List.all_eq_true.mpr fun d hd ↦ Nat.blt_eq.mpr ((lt d hd).trans (by decide))
      rw [codeKey,wide,Bool.cond_true,key]
    · exact ih h.2 i lt (by omega)

/-- Adjacent ranges join. -/
theorem Stored.join (h : Stored name w f a n) (u : Stored name w f (a+n) m) : Stored name w f a (n+m) :=
  fun i lo hi ↦ (Nat.lt_or_ge i (a+n)).elim (h i lo) fun ge ↦ u i ge (by omega)

/-- The number stands at the label of the place. -/
theorem Stored.label (h : Stored Real.nameAt w f a n) {i : ℕ} (lo : a ≤ i) (hi : i < a+n) (top : i < 60000) :
    ∃ c, w (widths (Real.label i)) = some c ∧ f i c = true := by
  obtain ⟨p,c,key,at',pass⟩ := h i lo hi
  have k : codeKey (widths (Real.label i)) = some (Real.key i) := labelAt_key Real.names_up top
  have same : Real.nameAt i = Real.key i := (Real.rate_present top).2
  rw [same] at key
  exact ⟨c,by rw [codeKey_inj k key]; exact at',pass⟩

/-- The number is positive. -/
noncomputable def positive (_ c : ℕ) : Bool := Nat.blt 0 c

theorem Stored.pos (h : Stored Real.nameAt w positive 0 60000) :
    Real.Places (fun i ↦ 0 < keepZ w (widths (Real.label i))) 0 60000 := by
  intro i lo hi
  obtain ⟨c,at',pass⟩ := h.label lo (by omega) hi
  rw [keepZ,at',Option.getD_some]
  exact Int.natCast_pos.mpr (Nat.blt_eq.mp pass)

/-- The number is the one of another table, by places. -/
noncomputable def equals (K : ℕ → ℕ) (i c : ℕ) : Bool := Nat.beq (K i) c

/-- **Two tables of kept sums agree**, one by places and one by codes. -/
theorem Stored.same {K : ℕ → ℕ} (h : Stored Real.nameAt w (equals K) 0 60000) :
    ∀ i < 60000, (K i : ℤ) = keepZ w (widths (Real.label i)) := by
  intro i hi
  obtain ⟨c,at',pass⟩ := h.label (Nat.zero_le i) (by omega) hi
  rw [keepZ,at',Option.getD_some,Nat.eq_of_beq_eq_true pass]

end Domino.Motif.Bind.KeepStore

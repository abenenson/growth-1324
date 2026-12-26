import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The feature bank and both upward banks hold every record that the rule reads.

A read past the end gives 0. Each literal is therefore compared once with the length that its
bank header gives, and each index of the rule is placed inside a literal. -/
namespace Tables

/-- `v` holds `n` fields of `s` bits: the last one is not empty and nothing lies above it. -/
def Full (s n v : ℕ) : Prop := 2^(s*(n-1)) ≤ v ∧ v < 2^(s*n)

instance (s n v : ℕ) : Decidable (Full s n v) :=
  inferInstanceAs (Decidable (2^(s*(n-1)) ≤ v ∧ v < 2^(s*n)))

/-- Record `i` is below the total and inside the literal of its own part. -/
abbrev Held (b : TableCodec.Bank) (i : ℕ) : Prop :=
  i < b.total ∧ ∃ n, i % b.per < n ∧ Full b.stride n (b.part i)

theorem phi_full0 : Full 44 190650 (phi.parts.get 0 2 0) := by decide +kernel
theorem phi_full1 : Full 44 190650 (phi.parts.get 0 2 1) := by decide +kernel
theorem phi_full2 : Full 44 55396 (phi.parts.get 0 2 2) := by decide +kernel
theorem fineUp_full : Full 64 56 (fineUp.parts.get 0 0 0) := by decide +kernel
theorem coarseUp_full : Full 64 56 (coarseUp.parts.get 0 0 0) := by decide +kernel

/-- No upward record is empty. A stored zero is the bias `2^63`. -/
theorem fineUp_stored : ∀ i, i < 56 → ¬ fineUp.nat i = 0 := by decide +kernel
theorem coarseUp_stored : ∀ i, i < 56 → ¬ coarseUp.nat i = 0 := by decide +kernel

theorem phi_held {j : ℕ} (lt : j < 436696) : Held phi j := by
  have low : j % 190650 < 190650 := Nat.mod_lt j (by decide)
  have place : j/190650 = 0 ∨ j/190650 = 1 ∨ j/190650 = 2 := by omega
  refine ⟨lt,?_⟩
  rcases place with e | e | e
  · refine ⟨190650,low,?_⟩
    change Full 44 190650 (phi.parts.get 0 2 (j/190650))
    rw [e]
    exact phi_full0
  · refine ⟨190650,low,?_⟩
    change Full 44 190650 (phi.parts.get 0 2 (j/190650))
    rw [e]
    exact phi_full1
  · have short : j % 190650 < 55396 := by omega
    refine ⟨55396,short,?_⟩
    change Full 44 55396 (phi.parts.get 0 2 (j/190650))
    rw [e]
    exact phi_full2

theorem fineUp_held {j : ℕ} (lt : j < 56) : Held fineUp j := by
  have e : j/131072 = 0 := by omega
  have low : j % 131072 < 56 := by omega
  refine ⟨lt,56,low,?_⟩
  change Full 64 56 (fineUp.parts.get 0 0 (j/131072))
  rw [e]
  exact fineUp_full

theorem coarseUp_held {j : ℕ} (lt : j < 56) : Held coarseUp j := by
  have e : j/131072 = 0 := by omega
  have low : j % 131072 < 56 := by omega
  refine ⟨lt,56,low,?_⟩
  change Full 64 56 (coarseUp.parts.get 0 0 (j/131072))
  rw [e]
  exact coarseUp_full

/-- Every feature of every site. -/
theorem feature_held {i q : ℕ} (hi : i < 16796) (hq : q < 26) : Held phi (26*i+q) :=
  phi_held (by omega)

/-- Every upward coefficient of every reserve, in both tiers. -/
theorem up_held {r d : ℕ} (hr : r < 8) (hd : d < 7) :
    Held fineUp (7*r+d) ∧ Held coarseUp (7*r+d) :=
  ⟨fineUp_held (by omega),coarseUp_held (by omega)⟩

/-- Truncating the last field of fineUpPart0 or phiPart2 violates the stated Full length. -/
theorem short_refused : ¬ Full 64 56 (fineUpPart0 % 2^(64*55)) ∧
    ¬ Full 44 55396 (phiPart2 % 2^(44*55395)) := by
  decide +kernel

end Tables

#print axioms Tables.feature_held
#print axioms Tables.up_held
#print axioms Tables.fineUp_stored
#print axioms Tables.coarseUp_stored
#print axioms Tables.short_refused

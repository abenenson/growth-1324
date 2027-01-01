module

public import Growth1324.Lower.TreeCoefficients.Certificate

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients.Grid
open TreeGaps RoundedParents
noncomputable section
variable {g : Grid} {r : ℚ} {m k : ℕ} {A D : Forest}

theorem Certified.sound (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2)
    (root : rootCheck r g.c = true) (h : g.Certified r m k A D) :
    g.Accurate r A D := by
  have hc := (rootCheck_iff lo).mp root
  induction h with
  | empty hz he =>
    obtain ⟨z0,e0⟩ := Rule.at_zero lo hi
    constructor
    · rwa [hz, z0]
    · rintro ⟨L,R⟩ h
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
      rwa [he,e0]
  | @step A D s _ pos ok _ _ hz he left right =>
    obtain ⟨eqZ,eqE⟩ := recurrence lo hi pos
    obtain ⟨dz,de⟩ := smallRoot_denoms lo hi
    have hb := fun e h => (g.lower_b r (ok e h) (left e h) (right e h)).2
    have zle := checked_Z (b := fun e => g.b r (s e)) hc.2 hb dz eqZ hz
    refine ⟨zle, fun P hp => ?_⟩
    have len : P.1.length ≤ A.length := by rw [← hp,List.length_append]; omega
    have eq := (cut_iff A P len).mpr ⟨hp,rfl⟩
    rw [eq]
    exact checked_E hc (hb _ len) zle de (eqE _ len) (he _ len)

/-- A price for a single address, in output then input order.
Zero is available everywhere, including outside the triangular region. -/
def Quote (g : Grid) (r : ℚ) (m k : ℕ) (d a : Tree) (v : ℚ) :=
  v = 0 ∨ (g.Certified r m k (MaskedJoins.children a) (MaskedJoins.children d) ∧
    divCheck (r^2 * g.z (MaskedJoins.children a) (MaskedJoins.children d)) ((1-r)^2) v = true)

def exactEntry (r : ℚ) (d a : Tree) :=
  T r (MaskedJoins.children d) (MaskedJoins.children a)

theorem Quote.sound (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2)
    (root : rootCheck r g.c = true) {d a : Tree} {v : ℚ} (h : g.Quote r m k d a v) :
    0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ exactEntry r d a := by
  rcases h with h | ⟨h,c⟩
  · rw [h,Rat.cast_zero]
    exact ⟨le_rfl,mul_nonneg (by positivity) (tsum_nonneg (term_nn _ _))⟩
  · exact checked_tree hi (h.sound lo hi root).1.2 c

theorem aligned (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2)
    (root : rootCheck r g.c = true) {K : Tree → Tree → ℚ}
    (quotes : ∀ d a, g.Quote r m k d a (K d a)) (budget : ℕ) :
    AlignedTransfer.Lowering
      (AlignedTransfer.restricted half (fun d a => (K d a : ℝ)) budget)
      (AlignedTransfer.tensor (exactEntry r)) :=
  AlignedTransfer.Lowering.cut (fun d a => (quotes d a).sound lo hi root) half budget

open AlignedTransfer

theorem aligned_empty (K : Tree → Tree → ℝ) (budget : ℕ) :
    restricted half K budget [] [] = 1 := by simp [restricted,cost,tensor]

theorem aligned_unequal (K : Tree → Tree → ℝ) (budget : ℕ) {J I : Forest}
    (ne : J.length ≠ I.length) : restricted half K budget J I = 0 := by
  unfold restricted
  split
  · rename_i h
    clear h
    induction J generalizing I with
    | nil => cases I <;> simp_all [tensor]
    | cons d J ih =>
      cases I with
      | nil => rfl
      | cons a I =>
        rw [tensor, ih (I := I) (by simpa using ne), mul_zero]
  · rfl

end
end Growth1324.Lower.TreeCoefficients.Grid

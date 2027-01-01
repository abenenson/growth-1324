module

public import Growth1324.Lower.TreeCoefficients.Alphabet

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Filter Topology
noncomputable section
variable {m : ℕ} (hm : 2 ≤ m) (S : Finset Tree) {p : ℝ}

theorem entries {r : ℕ → ℝ} (hp : 0 < p) (hq : p < 1/2)
    (pos : ∀ n, 0 < r n) (lt : ∀ n, r n < p) (rad : Tendsto r atTop (𝓝 p))
    (d a : Tree) :
    Tendsto (fun n => AlignedTransfer.T (trees hm (alphabet n)) (r n) d a)
      atTop (𝓝 (T p (MaskedJoins.children d) (MaskedJoins.children a))) := by
  obtain ⟨D,rfl⟩ := children d
  obtain ⟨A,rfl⟩ := children a
  have hc (F : Forest) : MaskedJoins.children (node F) = F := by
    rw [node_eq, MaskedJoins.children_node]
  simp only [finite_entry, hc]
  exact tendsto_entry hp hq pos lt rad D A

/-- The full limit and its column expansion, before any lower approximation. -/
theorem endpoint (lo : 1/4 ≤ p) (hi : p < 1/2) :
    ∃ d : MaskedJoins.Data (reading hm S) p,
      d.limit = table hm S p ∧ Nonempty d.Expansion := by
  have hp : 0 < p := by linarith
  obtain ⟨r,inc,hr,rad⟩ := exists_seq_strictMono_tendsto' hp
  have pos := fun n => (hr n).1
  have lt := fun n => (hr n).2
  refine ⟨data hm S alphabet r pos lt inc.monotone rad (table hm S p)
    (fun k => entries hm hp hi pos lt rad k.1.val k.2.val)
    (table_pos hm S lo hi), rfl, ⟨expansion hm S _ (column hm S hp hi)⟩⟩

end
end Growth1324.Lower.TreeCoefficients

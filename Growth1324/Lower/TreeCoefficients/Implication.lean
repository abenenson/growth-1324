module

public import Growth1324.Lower.TreeCoefficients.Comparison

@[expose] public section

/-! The finite hypotheses for one candidate, in the order used by the proof.
Independent listings may enumerate the same domain in different orders.
The source inputs and outputs share a single coordinate equivalence.

This is the certificate given by a routed circuit. It needs a coordinate for each shape. The stored table
`data/lower-table.txt` has the other form, `SparsePacket` in `TreeCoefficients.SparsePacket`. -/
namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents BlockRenewal MaskedJoins PositiveCircuit Filter Topology
noncomputable section
variable {m n k w : ℕ} {hm : 2 ≤ m} {S : Finset Tree}

structure Packet (hm : 2 ≤ m) (S : Finset Tree) (n k w : ℕ) where
  cutoff : ℕ
  grid : Grid
  program : Program (trees hm S) n k w
  source : Source n k w
  fractions : Fin k → Fraction
  layout : Layout n
  route : Routing w (Fin layout.size)
  split : IntegerSplit.Data n
  forward : Fin layout.size → ℕ

namespace Packet
variable (C : Packet hm S n k w)

def linked : Bool :=
  if e : C.layout.check = true then C.source.check ⟨C.layout,e⟩ C.route C.fractions else false

/-- The grid derivations access only the addresses used by parameter slots.
The two graph checks use the identical layout. -/
structure Valid (r : ℚ) : Prop where
  root : rootCheck r C.grid.c = true
  prices : ∀ j, parameterCheck C.grid r C.cutoff (C.fractions j) (C.program.key j)
  labels : C.program.Checks (reading hm S) r C.source
  routing : C.linked = true
  loss : 8+5*m ≤ C.split.loss
  accept : IntegerSplit.accept C.layout C.split C.forward = true

variable {C} {r : ℚ}

theorem Valid.bound (ok : C.Valid r) (lo : 1/4 ≤ (r : ℝ)) (hi : (r : ℝ) < 1/2) :
    1 / (r : ℝ)^2 < Growth1324.Forest.Strip.L := by
  let := index_finite hm S
  obtain ⟨e,pass⟩ := IntegerSplit.accepted C.split C.layout C.forward ok.accept
  let g : Graph n := ⟨C.layout,e⟩
  have check : C.source.check g C.route C.fractions = true := by
    have h := ok.routing
    rw [linked,dite_eq_left e] at h
    exact h
  have bounds : ∀ j, (C.fractions j).real ≤ C.program.parameters (table hm S r) j :=
    fun j => parameter_sound lo hi ok.root _ _ (ok.prices j)
  obtain ⟨D,lim,⟨X⟩⟩ := endpoint hm S lo hi
  have hp := price_ok lo hi
  have low : ∀ v, Inside v → 0 ≤ C.program.lowered g v ∧
      C.program.lowered g v ≤ (reading hm S).step hp D.limit v := by
    rw [lim]
    exact Program.compare hp ok.labels check (table_nn hm S r) bounds
  rcases D.alternative X lo hi low with sol | growth
  · exact (C.program.excludes (g := g) pass ok.loss _ sol.lower sol.supersolution.2).elim
  · exact growth

theorem strict {a q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (lo : 1/4 ≤ (a : ℝ)/q) (hi : (a : ℝ)/q < 1/2)
    (ok : C.Valid ((a : ℚ)/q)) : (q : ℝ)^2 / (a : ℝ)^2 < Growth1324.Forest.Strip.L := by
  have e : (((a : ℚ)/q : ℚ) : ℝ) = (a : ℝ)/q := by simp
  have b := ok.bound (by rwa [e]) (by rwa [e])
  rw [e] at b
  refine lt_of_eq_of_lt ?_ b
  field_simp

theorem ordinary {a q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (lo : 1/4 ≤ (a : ℝ)/q) (hi : (a : ℝ)/q < 1/2)
    (ok : C.Valid ((a : ℚ)/q)) :
    ∃ L : ℝ, Tendsto (fun j : ℕ ↦ (Growth1324.a j : ℝ) ^ (1 / (j : ℝ))) atTop (𝓝 L) ∧
      (q : ℝ)^2 / (a : ℝ)^2 < L :=
  ⟨Growth1324.Forest.Strip.L, Growth1324.Forest.Strip.root_limit, strict ha hq lo hi ok⟩

end Packet
end
end Growth1324.Lower.TreeCoefficients

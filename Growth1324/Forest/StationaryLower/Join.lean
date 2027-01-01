module

public import Growth1324.Forest.StationaryLower.Condition
public import Growth1324.Forest.StationaryLower.Rate
public import Growth1324.Forest.ProjectedEntropy

@[expose] public section

/-! # A matching stationary law from complete blocks -/

noncomputable section
namespace Growth1324.Forest.StationaryLower
open RowLaw ProjectedEntropy
open ReflectedEdge (avg info info_congr)

variable {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω} {t : ℕ}
  {u : Ω → Tile t} {P : Law 4}

theorem recover_track (w : Tile t) (i : Fin 2) :
    bits (prepend (signs (2*t) (w.track i)) (stream i default)) (2*t) = w.track i := by
  have e := read_row i (prepend w.block default) (4*t)
  rw [w.read_block, w.visits, w.stream_block] at e
  exact e.symm

theorem row_information (p : ReflectedEdge.Dist Ω) (u : Ω → Tile t) (i : Fin 2) :
    info p (rowBlock u i) = info p (fun a ↦ (u a).track i) := by
  apply info_congr
  intro a b
  constructor
  · intro e
    rw [← recover_track (u a) i, ← recover_track (u b) i]
    exact congrArg (fun w ↦ bits (prepend w (stream i default)) (2*t)) e
  · exact fun e ↦ congrArg (signs (2*t)) e

theorem joined_matching [NeZero t] (h : P = step p (fun a ↦ (u a).block) P)
    (same : ∀ F : Trace.Bits → ℝ, avg p (fun a ↦ F ((u a).track 0)) =
      avg p (fun a ↦ F ((u a).track 1))) : joined h ∈ matching := by
  rw [matching_iff, conditioned_phase, conditioned_phase]
  apply congrArg (phase (2*t))
  apply fixed_unique (NeZero.pos _) (row_fixed h 0)
  refine (row_fixed h 1).trans ?_
  apply law_ext
  intro j w
  have hw := (clopen_cyl w).2.measurableSet
  unfold prob
  rw [mass_step _ _ _ hw, mass_step _ _ _ hw]
  exact (same (fun v ↦ mass (P.map (stream 1)) (prepend (signs (2*t) v) ⁻¹' cyl w))).symm

theorem joined_score [NeZero t] (h : P = step p (fun a ↦ (u a).block) P) :
    score (joined h) 0 =
      (info p (fun a ↦ (u a).block) - info p (fun a ↦ (u a).track 0)) / t := by
  rw [score, conditioned_phase, phase_rate (row_fixed h 0), row_information]
  change 4 * rate (phase (4*t) P) - _ = _
  rw [phase_rate h]
  push_cast
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne t
  field_simp

/-- Only the two marginal laws are equated. Joint information still includes the shuffle. -/
theorem join_pairs (ht : 1 ≤ t) (p : ReflectedEdge.Dist Ω) (z : Ω → Bundle.Triple)
    (ok : ∀ a, ReflectedEdge.LegalPair t (z a))
    (same : ∀ F : Trace.Bits → ℝ, avg p (fun a ↦ F (z a).first) =
      avg p (fun a ↦ F (z a).second)) :
    ∃ R ∈ matching, score R 0 = (info p z - info p (fun a ↦ (z a).first)) / t := by
  let _ : NeZero t := ⟨by omega⟩
  let u := fun a ↦ Tile.ofPair (z a) (ok a)
  have e (a) : Bundle.project (u a).letters = z a := Tile.ofPair_project _ _
  have l (a) : (u a).track 0 = (z a).first := congrArg Bundle.Triple.first (e a)
  have r (a) : (u a).track 1 = (z a).second := congrArg Bundle.Triple.second (e a)
  have joint : info p (fun a ↦ (u a).block) = info p z := by
    apply info_congr
    intro a b
    constructor
    · intro eq
      exact (e a).symm.trans ((congrArg Bundle.project ((u a).recover eq)).trans (e b))
    · intro eq
      have build (x y : Bundle.Triple) (hx : ReflectedEdge.LegalPair t x)
          (hy : ReflectedEdge.LegalPair t y) (hxy : x = y) :
          (Tile.ofPair x hx).block = (Tile.ofPair y hy).block := by subst y; rfl
      exact build _ _ (ok a) (ok b) eq
  obtain ⟨P,h⟩ := exists_fixed p (fun a ↦ (u a).block) (NeZero.pos _)
  refine ⟨joined h, joined_matching h ?_, ?_⟩
  · intro F
    simp_rw [l, r]
    exact same F
  · rw [joined_score h, joint]
    simp_rw [l]

end Growth1324.Forest.StationaryLower

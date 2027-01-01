module

public import Growth1324.Forest.StationaryLower.Tile

@[expose] public section

/-! # Almost sure support on concatenations of complete expansions -/

noncomputable section
open MeasureTheory Finset
namespace Growth1324.Forest.StationaryLower
open RowLaw

variable {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω} {t : ℕ}
  {u : Ω → Tile t} {P : Law 4}

theorem first_tile (h : P = step p (fun a ↦ (u a).block) P) :
    ∀ᵐ x ∂(P : Measure (W 4)), ∃ a, read x (4*t) = (u a).letters := by
  let A := ⋃ a, cyl (u a).block
  have hm : MeasurableSet A := MeasurableSet.iUnion fun a ↦
    (clopen_cyl (u a).block).2.measurableSet
  have full : ∀ᵐ x ∂(P : Measure (W 4)), x ∈ A := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    change mass P Aᶜ = 0
    rw [fixed_mass h hm.compl]
    have e (a : Ω) : prepend (u a).block ⁻¹' Aᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hx (Set.mem_iUnion.mpr ⟨a, pref_prepend _ _⟩)
    simp [ReflectedEdge.avg, e, mass]
  filter_upwards [full] with x hx
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  change pref (4*t) x = (u a).block at ha
  refine ⟨a, ?_⟩
  have e : read x (4*t) = read (prepend (u a).block x) (4*t) := by
    unfold read
    apply congrArg List.ofFn
    funext j
    exact congrArg decode (congrFun (ha.trans (pref_prepend _ _).symm) j)
  rw [e, Tile.read_block]

theorem full_prefix (h : P = step p (fun a ↦ (u a).block) P) (j : ℕ) :
    ∀ᵐ x ∂(P : Measure (W 4)), ∃ ws : List Bundle.Letters,
      (∀ v ∈ ws, Bundle.LegalExpansion v) ∧ read x (j*(4*t)) = ws.flatten := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun x ↦ ⟨[], by simp, by simp [read]⟩
  | succ j ih =>
    have e : (P : Measure (W 4)).map (shift (4*t)) = (P : Measure (W 4)) := by
      have eq : P.map (shift (4*t)) = P := by
        apply law_ext
        intro n w
        have hw := (clopen_cyl w).2.measurableSet
        unfold prob
        rw [mass_map P (continuous_shift _).measurable hw, fixed_shift h hw]
      exact congrArg (fun R : Law 4 ↦ (R : Measure (W 4))) eq
    have after := ae_of_ae_map (μ := (P : Measure (W 4)))
      (continuous_shift (4*t)).measurable.aemeasurable
      (p := fun x ↦ ∃ ws : List Bundle.Letters,
        (∀ v ∈ ws, Bundle.LegalExpansion v) ∧ read x (j*(4*t)) = ws.flatten) (by rw [e]; exact ih)
    filter_upwards [first_tile h, after] with x hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨ws,leg,he⟩ := hy
    refine ⟨(u a).letters :: ws, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (u a).legal
      · exact leg v hv
    · rw [Nat.succ_mul, Nat.add_comm, read_add, ha, he, List.flatten_cons]

theorem passing_window [NeZero t] (h : P = step p (fun a ↦ (u a).block) P) (s n : ℕ) :
    ∀ᵐ x ∂(P : Measure (W 4)), Bundle.Passing (read (shift s x) n) := by
  have le : s+n ≤ (s+n)*(4*t) := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
  filter_upwards [full_prefix h (s+n)] with x hx
  obtain ⟨ws,leg,he⟩ := hx
  have pass := Bundle.concatenate ws leg
  rw [← he, hr, read_add, read_add x s n] at pass
  exact pass.factor

theorem forbidden [NeZero t] (h : P = step p (fun a ↦ (u a).block) P)
    (n : ℕ) (w : Word 4 n) (bad : badPair w ∨ witness w) : prob (phase (4*t) P) w = 0 := by
  rw [prob, phase_mass _ _ (clopen_cyl w).2.measurableSet]
  have zero (s : ℕ) : mass P (shift s ⁻¹' cyl w) = 0 := by
    have avoid : ∀ᵐ x ∂(P : Measure (W 4)), x ∉ shift s ⁻¹' cyl w := by
      filter_upwards [passing_window h s n] with x hx
      intro hw
      change pref n (shift s x) = w at hw
      rw [← hw] at bad
      exact bad.elim (no_pair _ hx) (no_witness _ hx)
    rw [mass, measureReal_eq_zero_iff]
    have hz := ae_iff.mp avoid
    simp only [not_not] at hz
    exact hz
  simp [zero]

end Growth1324.Forest.StationaryLower

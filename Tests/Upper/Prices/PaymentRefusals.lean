import Tests.Upper.Prices.Payments

open ExactGap FreeRound PayCheck RootBinding Contour Graph.Binding.Mask
open Graph.Binding (Tables jump)
namespace PayRejection

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (d : Tables) (b : Book n)
  {w : Graph.Word} (hw : w ∈ Graph.codes) (ne : w ≠ [])

include hw ne

theorem wrongList (bad : b.tags w ≠ (prefixes w).map Graph.tag) :
    PayCheck.check e q d b ≠ true := by
  intro h
  obtain ⟨v,r,_⟩ := checked_root e q d b h hw ne
  exact bad (of_decide_eq_true (Bool.and_eq_true_iff.mp r).1)

theorem lostBang (bad : 1 ∉ b.tags w) : PayCheck.check e q d b ≠ true := by
  intro h
  obtain ⟨v,r,_⟩ := checked_root e q d b h hw ne
  have t := (Bool.and_eq_true_iff.mp r).1
  exact bad ((tags_exact t 1).mpr ⟨[],⟨rfl,Or.inl rfl,by decide⟩,⟨w,rfl⟩,rfl⟩)

theorem address {a : ℤ} (hr : readRoot d w = some a) (h : PayCheck.check e q d b = true) :
    0 < a ∧ rowOK e q b (b.out ((a.toNat-1)/8) ((a.toNat-1)%8)) w = true := by
  have k := (Bool.and_eq_true_iff.mp (all_codes e q d b h hw)).2
  rw [ite_eq_right ne,hr,atRoot,Bool.and_eq_true,decide_eq_true_eq] at k
  exact k

theorem actualRow {c : ℕ} (hr : readRoot d w = some (jump c 0))
    (h : PayCheck.check e q d b = true) : rowOK e q b (b.out c 0) w = true := by
  have t := (address e q d b hw ne hr h).2
  obtain ⟨dv,md⟩ := Graph.decode c 0 (by decide)
  rw [jump,Int.toNat_natCast,dv,md] at t
  exact t

theorem wrongBlock {c : ℕ} (hr : readRoot d w = some (jump c 0))
    (other : ℕ) (ok : rowOK e q b (b.out other 0) w = true)
    (bad : rowOK e q b (b.out c 0) w = false) :
    c ≠ other ∧ PayCheck.check e q d b ≠ true := by
  constructor
  · intro he
    subst other
    rw [bad] at ok
    contradiction
  intro h
  rw [actualRow e q d b hw ne hr h] at bad
  contradiction

theorem lostGap {c : ℕ} (hr : readRoot d w = some (jump c 0)) (s : Site)
    (miss : gapOK e q b (b.out c 0) (transform b.free (b.out c 0) (b.g w)) w (e s) = false) :
    PayCheck.check e q d b ≠ true := by
  intro h
  have hit := checks_at e q b (actualRow e q d b hw ne hr h) (e s)
  rw [hit.2] at miss
  contradiction

theorem lowGauge {c : ℕ} (hr : readRoot d w = some (jump c 0))
    (bad : (b.g w * U)^2 < gaugeSq b.free (b.out c 0)) :
    PayCheck.check e q d b ≠ true := by
  intro h
  have t := actualRow e q d b hw ne hr h
  exact PayTests.badGauge _ _ _ bad (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).2).1

omit hw ne in
theorem lostCorrection (φ : Vec) (hn : φ 1 ≠ 0) : basisOK φ 0 ≠ true := by
  intro h
  unfold basisOK at h
  have total := (of_decide_eq_true h).2.2
  have nn (j : Fin 26) (_ : j ∈ Finset.univ) : 0 ≤ error φ 0 j := by
    unfold error
    split
    · simp
    split
    · exact mul_nonneg (by decide) (abs_nonneg _)
    exact le_rfl
  have one : 0 < error φ 0 1 := by
    change 0 < U/2 * |φ 1|
    exact mul_pos (by decide) (abs_pos.mpr hn)
  exact one.not_ge ((Finset.single_le_sum nn (Finset.mem_univ 1)).trans total)

end PayRejection

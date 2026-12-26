import Growth1324.Upper.Check.Payments.Rows.ThreeInequalities

namespace PayPack
open ExactGap PayCheck GlobalCheck Sharded

variable {n : ℕ} (e : Contour.Site ≃ Fin n) (q : Weights)

/-- Nonnegative transition weights have total mass Q at each nonterminal level. -/
theorem accum_bound {f : Fin n → ℤ} {M : ℤ} (hf : ∀ i, |f i| ≤ M)
    (k : ℕ) (s : Contour.State) : |accum e q f k s| ≤ Q^k*M := by
  have pos : 0 ≤ Q := by decide
  induction k generalizing s with
  | zero => rw [accum,pow_zero,one_mul]; exact hf _
  | succ k ih =>
    have lo : 0 ≤ num q s := Int.natCast_nonneg _
    have hi : 0 ≤ Q-num q s := by
      have := (q s).isLt
      change 0 ≤ (1073741824 : ℤ) - (q s).val
      omega
    have pk := pow_nonneg pos k
    rw [accum]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hi,abs_of_nonneg lo,abs_of_nonneg pk]
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf _) hi) pk)
      (mul_le_mul_of_nonneg_left (ih _) lo))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem psiBound (b : Book n) (j : Fin 26) (h : ∀ i, |b.φ i j| ≤ offset)
    (i : Fin n) : |psiAt e q b i j| ≤ gapOffset := by
  unfold psiAt
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (Q-A)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h i) (abs_nonneg (Q*Q^10)))
    (mul_le_mul_of_nonneg_left (accum_bound e q h 10 (Scan.init e i))
      (abs_nonneg (Q-A))))
  decide +kernel

theorem treeBound {β : ℤ} (nonneg : 0 ≤ β) (s fuel n : ℕ) (f : Packed.Vec)
    (h : ∀ i, i < n → |f i| ≤ β) : (tree s β fuel n f).2 ≤ β := by
  induction fuel generalizing n f with
  | zero => exact nonneg
  | succ fuel ih =>
    rw [tree]
    split
    · exact nonneg
    split
    · exact h 0 (by omega)
    exact max_le (ih _ _ fun i hi => h i (by omega)) (ih _ _ fun i hi => h _ (by omega))

theorem sourceIff {s n : ℕ} {β : ℤ} {f : Packed.Vec} {c : Cell}
    (lo : 0 ≤ β) (hi : β+β < Packed.base s) :
    source s n β f c = true ↔ c = tree s β n n f ∧ ∀ i, i < n → |f i| ≤ β := by
  constructor
  · intro h
    obtain ⟨eq,le,_⟩ := of_decide_eq_true h
    exact ⟨eq,fun i hi => ((sourceSpec h).2.1 i hi).trans le⟩
  rintro ⟨rfl,bound⟩
  have z := treeBound lo s n n f bound
  exact decide_eq_true ⟨rfl,z,lt_of_le_of_lt (add_le_add_left z _) hi⟩

/-- A passing wide feature column discharges the size constraints at both other encodings.
Only equality with the canonical data and maximum remains. -/
theorem otherColumns (b : Book n) (C : Columns) (j : Fin 26)
    (h : columnOK 480 offset b.φ C.phiWide j = true) :
    (columnOK 152 offset b.φ C.phiThin j = true ↔
      C.phiThin j = tree 152 offset n n (fun i => extend b.φ i j)) ∧
    (columnOK 480 gapOffset (psiAt e q b) C.psi j = true ↔
      C.psi j = tree 480 gapOffset n n (fun i => extend (psiAt e q b) i j)) := by
  have bound := ((sourceIff (by decide +kernel : 0 ≤ offset)
    (by decide +kernel : offset + offset < Packed.base 480)).mp h).2
  have raw (i : Fin n) : |b.φ i j| ≤ offset := by
    simpa only [atIndex] using bound i.val i.isLt
  have gap (i : ℕ) (hi : i < n) : |extend (psiAt e q b) i j| ≤ gapOffset := by
    rw [extend,dite_eq_left hi]
    exact psiBound e q b j raw _
  unfold columnOK
  rw [sourceIff (by decide +kernel : 0 ≤ offset) (by decide +kernel : offset + offset < Packed.base 152),
    sourceIff (by decide +kernel : 0 ≤ gapOffset) (by decide +kernel : gapOffset + gapOffset < Packed.base 480)]
  exact ⟨and_iff_left bound,and_iff_left gap⟩

/-- Optional Boolean grouping. The join also accepts the individual literal equalities. -/
def precheck (x : Input) (C : Columns) :=
  let b := payBook x.data
  (onesOK 480 x.data.n C.wide && onesOK 152 x.data.n C.thin) &&
  (every (columnOK 480 offset b.φ C.phiWide) &&
  (every (columnOK 152 offset b.φ C.phiThin) &&
  (every (columnOK 480 gapOffset (psiAt x.data.e x.data.q b) C.psi) &&
  (countOK && Graph.Binding.checkRange (cacheOK b C) 13 1 6918))))

theorem precheckIff (x : Input) (C : Columns) : precheck x C = true ↔ Checked x C := by
  simp only [precheck,Checked,Certified,Bool.and_eq_true,all_sites,Graph.Binding.checkRange_iff]
  have eq : (6918 : ℕ) ≤ 2^13 := by decide
  simp only [eq,true_and,show ∀ l : ℕ, l < 1 + 6918 ↔ l ≤ 6918 by omega,
    show ∀ l : ℕ, 1 ≤ l ↔ 0 < l by omega]

end PayPack

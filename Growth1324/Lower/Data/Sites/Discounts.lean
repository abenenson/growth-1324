module

public import Growth1324.Lower.Finite.Sites.EightySiteWord
meta import Growth1324.Shared.TableCommands

/-! # The discounts of all 2,400 sources at eighty sites

Read from checked bytes, in the order of the common list of sources. `fees_ok` proves that the numbers 0 to 2399
are there, each once, that no lane holds a bit above the first 104, and that every lane holds a positive number.
`fee_present` gives the word of a source and what a reader sees in it at one site. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SiteWords.Real
open PackedSite

noncomputable def fees0 : Bank := rawBank% "raw/bill-discounts/discounts-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def fees1 : Bank := rawBank% "raw/bill-discounts/discounts-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def fees2 : Bank := rawBank% "raw/bill-discounts/discounts-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def fees3 : Bank := rawBank% "raw/bill-discounts/discounts-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def fees4 : Bank := rawBank% "raw/bill-discounts/discounts-4.bin" 1 240 352 0 352
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

/-- The words of all sources, by the index of the source. -/
noncomputable def fees : Bank := .fork 1023 (.fork 511 fees0 fees1) (.fork 1535 fees2 (.fork 2047 fees3 fees4))

theorem fees0_ok : fees0.holds feeWord 0 512 = true := by decide +kernel
theorem fees1_ok : fees1.holds feeWord 512 1024 = true := by decide +kernel
theorem fees2_ok : fees2.holds feeWord 1024 1536 = true := by decide +kernel
theorem fees3_ok : fees3.holds feeWord 1536 2048 = true := by decide +kernel
theorem fees4_ok : fees4.holds feeWord 2048 2400 = true := by decide +kernel

/-- **Exactly the 2,400 words are there**, and each one is a discount word. -/
theorem fees_ok : fees.holds feeWord 0 2400 = true := by
  simp only [fees,Bank.holds,Bool.and_eq_true]
  exact ⟨⟨fees0_ok,fees1_ok⟩,fees2_ok,fees3_ok,fees4_ok⟩

/-- The discount of a source at a site, as every reader sees it. -/
noncomputable def fee (a : Fin 80) (q : ℕ) : ℤ := ((fees.get q).map fun z ↦ Form.read a (low z)).getD 0

/-- Every discount is stored, and the two parts give back the number in the lane. -/
theorem fee_present {q : ℕ} (hq : q < 2400) : ∃ z, fees.get q = some z ∧ ∀ a, FeeLane z a ∧
    fee a q = ((digit z a.val : ℕ) : ℤ) ∧ 0 < fee a q := by
  obtain ⟨z,hz,ok⟩ := Bank.holds_get fees_ok (Nat.zero_le q) hq
  refine ⟨z,hz,fun a ↦ ?_⟩
  have l := feeWord_lane ok a
  have e : fee a q = Form.read a (low z) := by rw [fee,hz]; rfl
  exact ⟨l,e.trans l.value,e ▸ l.stored⟩

/-- There is no discount for an index past the last source. -/
theorem fee_absent {q : ℕ} (hq : 2400 ≤ q) : fees.get q = none := Bank.holds_none fees_ok (.inr hq)

end Domino.Motif.Bind.SiteWords.Real

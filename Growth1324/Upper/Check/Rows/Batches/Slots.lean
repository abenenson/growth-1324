import Growth1324.Upper.Check.Rows.Batches.Masks

open Packed Assembly Coefficient BlockZ
namespace BatchZ

variable {k n : ℕ} (sel : Fin k → Bool) (w : Fin k → FreeRound.Vec)
    (D : Tier n) (d : Data D) (S : ReadZ.Layout D) (L : TablesZ D)
    (P : Policy) (r : Fin 8) (x : Fin k → Key D → ℤ)

def protect := PayCheck.every fun b =>
  if sel b then outputOK D L (w b) && decide (∀ j, pad P j → w b j = 0) else true

theorem protectSpec : protect sel w D L P = true ↔
    ∀ b, sel b → outputOK D L (w b) = true ∧ ∀ j, pad P j → w b j = 0 := by
  simp only [protect,PayCheck.all_sites]
  apply forall_congr'
  intro b
  by_cases h : sel b <;> simp [h]

/-- Two widths, one target and one bias across all fields in the slot. -/
def fields (t u : ℕ) (f : Field → ℤ) :=
  let c := bias t k
  let a := target t k (selectAt sel)
  let exactMask := mask t k (selectAt sel) (fun _ => 0)
  let full := mask t k (selectAt sel) (fun _ => u+1)
  PayCheck.every fun i : Field => test (f i) c (if pad P i then exactMask else full) a

theorem fieldsEq (t u : ℕ) (f : Field → ℤ) :
    fields sel P t u f = true ↔ ∀ i, maskedTest sel t (bits P u i) (f i) = true := by
  simp only [fields,PayCheck.all_sites]
  apply forall_congr'
  intro i
  by_cases h : pad P i <;> simp [h,bits,maskedTest]

def slot (v : Key D → ℤ) (ones : ℤ) :=
  if ∃ b, sel b = true then
    protect sel w D L P &&
    fields sel P L.t d.r (fun i => residual sel w D d S L P r i v ones)
  else true

theorem slotSpec (hi : ReadZ.inverse D S = true)
    (hc : colOK L.t (L.C r) (matrix D d r) = true)
    (hr : rowRoom P L.t d.r L.cap L.wc (matrix D d r) = true)
    (hx : ∀ b j, |x b j| ≤ L.cap j) :
    slot sel w D d S L P r (atKey D (columns D (L.t+1) x)) (gather (L.t+1) (fun _ : Fin k => 1)) = true ↔
      ∀ b, sel b → outputOK D L (w b) = true ∧
        rowTest P L.t d.r (dot (x b) (L.C r)) (w b) = true := by
  by_cases live : ∃ b, sel b = true
  · rw [slot,ite_eq_left live,Bool.and_eq_true,protectSpec,fieldsEq]
    have eq (out : ∀ b, sel b → outputOK D L (w b) = true) (i : Field) :=
      maskSpec sel _ (residualEq sel w D d S L P r i x hi)
        (envelope sel w D d L P r i x hr hx out live)
        (show bits P d.r i ≤ L.t by
          have hr2 := hr
          simp only [rowRoom,decide_eq_true_eq] at hr2
          have a := hr2.1
          unfold bits
          split <;> omega)
    have wc (b : Fin k) (hw : outputOK D L (w b) = true) : ∀ j, |w b j| ≤ L.wc := by
      exact uncap D L (w b) hw
    have row (b : Fin k) (hw : outputOK D L (w b) = true) :=
      rowLin (x := x b) (w := w b) hc hr (hx b) (wc b hw)
    constructor
    · rintro ⟨g,tests⟩ b hb
      obtain ⟨out,padOK⟩ := g b hb
      refine ⟨out,(row b out).mpr (PayCheck.all_sites.mpr ?_)⟩
      intro i
      apply (field P d.r _ _ i).mpr
      have e := (eq (fun a ha => (g a ha).1) i).mp (tests i) b hb
      simpa only [takeW,ite_eq_left hb,error] using And.intro (padOK i) e
    intro all
    have f (b : Fin k) (hb : sel b) (i : Field) := (field P d.r _ _ i).mp
      (PayCheck.all_sites.mp ((row b (all b hb).1).mp (all b hb).2) i)
    refine ⟨fun b hb => ⟨(all b hb).1, fun i => (f b hb i).1⟩,?_⟩
    intro i
    apply (eq (fun a ha => (all a ha).1) i).mpr
    intro b hb
    simpa only [takeW,ite_eq_left hb,error] using (f b hb i).2
  rw [slot,ite_eq_right live]
  push Not at live
  simp [live]

end BatchZ

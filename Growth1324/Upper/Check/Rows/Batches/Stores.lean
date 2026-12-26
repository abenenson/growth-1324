import Growth1324.Upper.Check.Rows.Batches.Slots

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace BatchZ

abbrev Addr := Fin 392348

variable {n k : ℕ} (D : Tier n) (d : Data D) (S : ReadZ.Layout D) (L : TablesZ D)
    (P : Policy) (x : Fin k → BlockZ.Input D) (b : PayCheck.Book n) (p : Plan)
    (addr : Fin k → Addr)

/-- A slot in the union is tested once, with its own selection predicate. -/
def stores :=
  let v := columns D (L.t+1) (fun a => dataVec D (x a))
  let ones := gather (L.t+1) (fun _ : Fin k => 1)
  PayCheck.every fun s : Fin 8 =>
    let m := Vector.ofFn fun a => decide (Used p (addr a) s)
    slot (lookup m) (fun a => b.out (addr a) s) D d S L P (Floor.cap s) (atKey D v) ones

theorem storesSpec (hi : ReadZ.inverse D S = true) (h : BlockZ.ready D d L P = true)
    (hx : ∀ a, inputOK D L (x a) = true) :
    stores D d S L P x b p addr = true ↔
    ∀ a, storeZ D d L (x a) b p (addr a) P = true := by
  simp only [BlockZ.ready,Bool.and_eq_true,PayCheck.all_sites] at h
  simp only [inputOK,decide_eq_true_eq] at hx
  simp only [stores,lookupEq,PayCheck.all_sites,storeZ]
  rw [forall_comm (α := Fin k) (β := Fin 8)]
  apply forall_congr'
  intro s
  obtain ⟨hc,hr⟩ := h.2 (Floor.cap s)
  rw [slotSpec _ _ D d S L P (Floor.cap s) (fun a => dataVec D (x a)) hi hc hr hx]
  apply forall_congr'
  intro a
  by_cases u : Used p (addr a) s <;> simp [write,u]

end BatchZ

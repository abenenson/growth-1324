import Growth1324.Upper.Check.Rows.Reads.SlotReads

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace ReadZ

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (m : Bool) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy) (T : Tables)

/-- Only the read step changes. Route and store continue using the original codes and book. -/
def check :=
  inputOK D L x && routeOK T p c x.coarse x.code && normTest D x L.u L.b L.H &&
  allReads D S V m x b p u c P &&
  storeZ D d L x b p c (P (p.coarse c))

theorem replace (hf : FitsF D d S) (hr : ready D d S L V m = true) :
    check D d S L V m x b p u c P T = true ↔
      guards D V m x b p u c = true ∧ BlockZ.check D d L x b p u c P T = true := by
  by_cases hx : inputOK D L x = true
  · have e := readsSpec D d S L V m x b p u c P hf hr hx
    simp only [check,BlockZ.check,Bool.and_eq_true,e]
    constructor
    · rintro ⟨⟨a,g,r⟩,w⟩
      exact ⟨g,⟨a,r⟩,w⟩
    rintro ⟨g,⟨a,r⟩,w⟩
    exact ⟨⟨a,g,r⟩,w⟩
  simp [check,BlockZ.check,hx]
/-- Given the expansion match and both readiness checks, the integer test is equivalent to the read guards, block guards and smallBlock together. -/
theorem client (hf : FitsF D d S) (hr : ready D d S L V m = true)
    (hb : BlockZ.ready D d L (P (p.coarse c)) = true) :
    check D d S L V m x b p u c P T = true ↔
      guards D V m x b p u c = true ∧ BlockZ.guards D L x b p c = true ∧
      smallBlock b p u c P D (block D d x) (expansion D d) T = true := by
  rw [replace D d S L V m x b p u c P T hf hr,BlockZ.client D d L x b p u c P T hb]

end ReadZ

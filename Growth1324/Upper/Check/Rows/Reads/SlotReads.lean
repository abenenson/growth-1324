import Growth1324.Upper.Check.Rows.Reads.PackedRead

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace ReadZ

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (m : Bool) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy)

def useWords := decide (2 ≤ D.l)

def ready :=
  aligned D d S && inverse D S && (if m then constants D S L V else true)

def guard (w : FreeRound.Vec) := if m then fits D V w else true

def compareRow (s : Fin 8) (width : ℕ) : Option FreeRound.Vec → Bool
  | none => false
  | some w => padded width w && guard D V m w &&
      (if m then packed D S V x s w else scalar D S x s w)

def slot (s : Fin 8) :=
  compareRow D S V m x s (P (narrow p c (x.code s))).width (get b p u c (x.code s))

def allReads := PayCheck.every (slot D S V m x b p u c P)

def guards := PayCheck.every fun s : Fin 8 =>
  (get b p u c (x.code s)).elim true (guard D V m)

theorem compareSpec (hf : FitsF D d S) (hr : ready D d S L V m = true)
    (hx : inputOK D L x = true) (s : Fin 8) (width : ℕ) (o : Option FreeRound.Vec) :
    compareRow D S V m x s width o = true ↔ o.elim true (guard D V m) = true ∧
    same width (input D (block D d x) (expansion D d) s) o = true := by
  simp only [ready,Bool.and_eq_true] at hr
  have eq := scalarSpec D d S x hr.1.1 hf hr.1.2 s
  cases o with
  | none => simp [compareRow,same]
  | some w =>
    cases m with
    | false => simp only [compareRow,guard,same,Option.elim,ite_false,Bool.false_eq_true,
        Bool.and_eq_true,and_true,true_and,eq w]
    | true =>
      by_cases hw : fits D V w = true
      · have e := packedSpec D S L V x s hr.1.2 hr.2 hx w hw
        simp only [compareRow,guard,same,Option.elim,ite_true,Bool.and_eq_true,hw,
          and_true,true_and,e,eq w]
      simp [compareRow,guard,hw]

theorem readsSpec (hf : FitsF D d S) (hr : ready D d S L V m = true)
    (hx : inputOK D L x = true) :
    allReads D S V m x b p u c P = true ↔ guards D V m x b p u c = true ∧
      reads b p u c P D (block D d x) (expansion D d) = true := by
  simp only [allReads,guards,reads,PayCheck.all_sites,slot,
    compareSpec D d S L V m x hf hr hx,forall_and]
  rfl

end ReadZ

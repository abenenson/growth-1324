import Tests.Upper.Rows.Reads.RoundingModes
import Tests.Upper.Rows.Reads.Boundaries

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed
namespace ReadZ

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (m : Bool) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy) (T : Tables)

theorem each (ok : check D d S L V m x b p u c P T = true) (s : Fin 8) :
    slot D S V m x b p u c P s = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact PayCheck.all_sites.mp ok.1.2 s

theorem slotFacts (hr : ready D d S L V m = true)
    (ok : check D d S L V m x b p u c P T = true) (s : Fin 8)
    {w : FreeRound.Vec} (hg : get b p u c (x.code s) = some w) :
    padded (P (narrow p c (x.code s))).width w = true ∧ guard D V m w = true ∧
      ∀ i, num D S x s i = w i * base S.h := by
  have e := each D d S L V m x b p u c P T ok s
  rw [slot,hg,compareRow,Bool.and_eq_true,Bool.and_eq_true] at e
  refine ⟨e.1.1,e.1.2,?_⟩
  have a : scalar D S x s w = true := by
    cases m with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at e
      exact e.2
    | true =>
      simp only [ready,Bool.and_eq_true,ite_true] at hr
      simp only [check,Bool.and_eq_true] at ok
      simp only [guard,ite_true] at e
      exact (packedSpec D S L V x s hr.1.2 hr.2 ok.1.1.1.1 w e.1.2).mp e.2
  simpa only [scalar,PayCheck.all_sites,decide_eq_true_eq] using a

theorem missing (s : Fin 8) (bad : get b p u c (x.code s) = none) :
    check D d S L V m x b p u c P T ≠ true := by
  intro ok
  have a := each D d S L V m x b p u c P T ok s
  simp [slot,bad,compareRow] at a

theorem wrongField (hr : ready D d S L V m = true) (s : Fin 8)
    {w : FreeRound.Vec} (hg : get b p u c (x.code s) = some w) (i : Field)
    (bad : num D S x s i ≠ w i * base S.h) :
    check D d S L V m x b p u c P T ≠ true :=
  fun ok => bad ((slotFacts D d S L V m x b p u c P T hr ok s hg).2.2 i)

theorem aliases (hr : ready D d S L V m = true) (s r : Fin 8)
    (h : x.code s = x.code r) (i : Field) (bad : num D S x s i ≠ num D S x r i) :
    check D d S L V m x b p u c P T ≠ true := by
  intro ok
  cases hg : get b p u c (x.code r) with
  | none => exact missing D d S L V m x b p u c P T r hg ok
  | some w =>
    have eq := slotFacts D d S L V m x b p u c P T hr ok
    exact bad (((eq s (show get b p u c (x.code s) = some w by rw [h,hg])).2.2 i).trans ((eq r hg).2.2 i).symm)

theorem padZero (s : Fin 8) {w : FreeRound.Vec} (hg : get b p u c (x.code s) = some w)
    (i : Field) (lo : (P (narrow p c (x.code s))).width ≤ i.val)
    (hi : i.val < 20) (bad : w i ≠ 0) :
    check D d S L V m x b p u c P T ≠ true := by
  intro ok
  have e := each D d S L V m x b p u c P T ok s
  rw [slot,hg,compareRow,Bool.and_eq_true,Bool.and_eq_true] at e
  have q := e.1.1
  unfold padded at q
  rw [decide_eq_true_eq] at q
  exact bad (q i lo hi)

theorem guardBound (w : FreeRound.Vec) (pass : guard D V true w = true) (i : Field) :
    |w i| ≤ V.wc := by
  simp only [guard,ite_true] at pass
  unfold fits at pass
  rw [decide_eq_true_eq] at pass
  exact pass i

theorem tooLarge (s : Fin 8) {w : FreeRound.Vec} (hg : get b p u c (x.code s) = some w)
    (i : Field) (bad : V.wc < |w i|) :
    check D d S L V true x b p u c P T ≠ true := by
  intro ok
  have e := each D d S L V true x b p u c P T ok s
  rw [slot,hg,compareRow,Bool.and_eq_true,Bool.and_eq_true] at e
  exact bad.not_ge (guardBound D V w e.1.2 i)

theorem outsideExtra (hr : ready D d S L V m = true) (s : Fin 8)
    {w : FreeRound.Vec} (hg : get b p u c (x.code s) = some w) (i : Field)
    (out : ∀ j, i ≠ D.pick j) (bad : (∑ l, x.B l * S.F s l i) ≠ w i * base S.h) :
    check D d S L V m x b p u c P T ≠ true := by
  apply wrongField D d S L V m x b p u c P T hr s hg i
  rw [unpicked D S x s (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).2 i out]
  exact bad

theorem codeZero (s : Fin 8) (h : x.code s = 0) :
    slot D S V m x b p u c P s =
    compareRow D S V m x s (P (p.coarse c)).width (some unitRow) := by
  simp [slot,h,Coefficient.get,narrow]

theorem route (ok : check D d S L V m x b p u c P T = true) :
    routeOK T p c x.coarse x.code = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

end ReadZ

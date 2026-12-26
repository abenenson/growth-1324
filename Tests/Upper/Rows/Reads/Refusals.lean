import Tests.Upper.Rows.Reads.Padding

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed
namespace ReadZ

def spill (t : ℕ) : Packed.Vec
  | 0 => base (t+1)
  | 1 => -1
  | _+2 => 0

theorem spillZero (t n : ℕ) : pack (t+1) (n+2) (spill t) = 0 := by
  rw [pack,pack]
  change base (t+1) + base (t+1) * (-1 + base (t+1) * pack (t+1) n (fun _ => 0)) = 0
  rw [pack_zero]
  ring

theorem carry26 (t : ℕ) :
    let v : FreeRound.Vec := fun j => spill t j.val
    word t v = 0 ∧ v 0 ≠ 0 ∧ v 1 < 0 ∧ ¬ |v 0| < base (t+1) := by
  intro v
  have b := base_pos (t+1)
  refine ⟨?_,b.ne',by change (-1 : ℤ) < 0; omega,?_⟩
  · refine Eq.trans ?_ (spillZero t 24)
    apply pack_eq
    intro i hi
    change i < 26 at hi
    simp [v,index,hi]
  change ¬ |base (t+1)| < base (t+1)
  rw [abs_of_pos b]
  exact lt_irrefl _

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (m : Bool) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy) (T : Tables)

theorem unusedRead (s : Fin 8) (unused : ¬ Used p c s)
    (bad : slot D S V m x b p u c P s ≠ true) :
    write D d L x b p c (P (p.coarse c)) s = true ∧
      check D d S L V m x b p u c P T ≠ true :=
  ⟨by simp [write,unused],fun ok => bad (each D d S L V m x b p u c P T ok s)⟩

theorem highMask (big : 256 ≤ p.use c)
    (ok : check D d S L V m x b p u c P T = true) (s : Fin 8) :
    ¬ Used p c s ∧ slot D S V m x b p u c P s = true :=
  ⟨fun used => big.not_gt used.2.2.1,each D d S L V m x b p u c P T ok s⟩

theorem matchedPadding (s : Fin 8) (w : FreeRound.Vec) (width : ℕ)
    (matched : ∀ i, num D S x s i = w i * base S.h)
    (i : Field) (lo : width ≤ i.val) (hi : i.val < 20) (bad : w i ≠ 0) :
    scalar D S x s w = true ∧ compareRow D S V m x s width (some w) ≠ true := by
  refine ⟨PayCheck.all_sites.mpr fun j => decide_eq_true (matched j),?_⟩
  intro e
  rw [compareRow,Bool.and_eq_true,Bool.and_eq_true] at e
  have q := e.1.1
  unfold padded at q
  rw [decide_eq_true_eq] at q
  exact bad (q i lo hi)

theorem misaligned (bad : d.r+1 ≠ 40+S.h ∨ S.f + d.a ≠ d.r+1) :
    ready D d S L V m ≠ true := by
  intro h
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  exact bad.elim (fun e => badShift D d S e a) (fun e => badProduct D d S e a)

end ReadZ

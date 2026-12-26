import Growth1324.Upper.Check.Rows.Reads.WordRead

open Assembly Coefficient Packed BlockZ
namespace ReadZ

variable {n : ℕ} (D : Tier n)

abbrev Column := Fin D.k ⊕ Fin D.l

structure Words (D : Tier n) where
  t : ℕ
  wc : ℤ
  C : Fin 8 → Column D → ℤ

variable (S : Layout D) (L : TablesZ D) (V : Words D) (x : Input D) (s : Fin 8)

def coeff : Column D → FreeRound.Vec :=
  Sum.elim (fun j i => if i = D.pick j then 1 else 0) (S.F s)

def vector : Column D → ℤ := Sum.elim (fun j => x.X (s,j)) x.B

def caps : Column D → ℤ :=
  Sum.elim (fun j => L.cap (.inl (s,j))) (fun l => L.cap (.inr (.inr l)))

def constants :=
  PayCheck.every fun r : Fin 8 =>
    colOK V.t (V.C r) (coeff D S r) &&
    room V.t S.h (caps D L r) V.wc (coeff D S r)

def fits (w : FreeRound.Vec) := decide (∀ i, |w i| ≤ V.wc)

def packed (w : FreeRound.Vec) :=
  decide (dot (vector D x s) (V.C s) - base S.h * word V.t w = 0)

theorem linear (hi : inverse D S = true) (i : Field) :
    lin (vector D x s) (coeff D S s) i = num D S x s i := by
  simp only [lin,Fintype.sum_sum_type,coeff,vector,Sum.elim_inl,Sum.elim_inr,
    mul_ite,mul_one,mul_zero,num,takeX,select D S (fun j => x.X (s,j)) hi i]

theorem limits (hx : inputOK D L x = true) (j : Column D) :
    |vector D x s j| ≤ caps D L s j := by
  cases j with
  | inl k => exact of_decide_eq_true hx (.inl (s,k))
  | inr l => exact of_decide_eq_true hx (.inr (.inr l))

theorem packedSpec (hi : inverse D S = true) (hc : constants D S L V = true)
    (hx : inputOK D L x = true) (w : FreeRound.Vec) (hw : fits D V w = true) :
    packed D S V x s w = true ↔ scalar D S x s w = true := by
  obtain ⟨c,r⟩ := Bool.and_eq_true_iff.mp (PayCheck.all_sites.mp hc s)
  unfold fits at hw
  rw [decide_eq_true_eq] at hw
  have eq := wordSpec (w := w) c r (limits D L x s hx) hw
  simp only [packed,decide_eq_true_eq,eq,linear D S x s hi,scalar,PayCheck.all_sites]

end ReadZ

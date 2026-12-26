import Growth1324.Upper.Check.Rows.Reads.PackedRead

open Assembly Coefficient BlockZ Packed
namespace ReadZ

/-- A zero word can encode two nonzero errors if the strict bound is removed. -/
theorem carry (s : ℕ) :
    let e : Packed.Vec := fun i => if i = 0 then base s else -1
    pack s 2 e = 0 ∧ e 0 ≠ 0 ∧ e 1 < 0 ∧ ¬ |e 0| < base s := by
  intro e
  have h := base_pos s
  refine ⟨by simp [e,pack],h.ne',by simp [e],?_⟩
  change ¬ |base s| < base s
  rw [abs_of_pos h]
  exact lt_irrefl _

theorem noCancellation {t h : ℕ} (v w : FreeRound.Vec)
    (fit : ∀ i, |residual h v w i| < base (t+1))
    (i : Field) (bad : v i ≠ w i * base h) :
    word t v - base h * word t w ≠ 0 :=
  fun e => bad ((whole fit).mp e i)

theorem signedWord (t h : ℕ) (w : FreeRound.Vec) (i : Field) (neg : w i < 0) :
    let v : FreeRound.Vec := fun j => w j * base h
    v i < 0 ∧ word t v - base h * word t w = 0 := by
  intro v
  have fit (j : Field) : |residual h v w j| < base (t+1) := by
    simp [residual,v]
  exact ⟨mul_neg_of_neg_of_pos neg (base_pos h),(whole fit).mpr fun _ => rfl⟩

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (x : Input D) (s : Fin 8)

theorem badShift (h : d.r+1 ≠ 40+S.h) : aligned D d S ≠ true :=
  fun e => h (of_decide_eq_true e).1

theorem badProduct (h : S.f + d.a ≠ d.r+1) : aligned D d S ≠ true :=
  fun e => h (of_decide_eq_true e).2

theorem shortScale (h : d.r+1 < 40) : aligned D d S ≠ true := by
  apply badShift
  omega

theorem exactShift (h : aligned D d S = true) (q : d.r+1 = 40) : S.h = 0 := by
  have e := (of_decide_eq_true h).1
  omega

theorem wrongF (l : Fin D.l) (i : Field) (bad : d.F s l i ≠ (S.F s l i : ℚ) / 2^S.f) :
    ¬ FitsF D d S := by
  intro hf
  unfold FitsF at hf
  rw [hf] at bad
  exact bad rfl

theorem unpicked (hi : inverse D S = true) (i : Field) (h : ∀ j, i ≠ D.pick j) :
    num D S x s i = ∑ l, x.B l * S.F s l i := by
  rw [num,takeX,← select D S (fun j => x.X (s,j)) hi i]
  simp [h]

theorem picked (hi : inverse D S = true) (j : Fin D.k) :
    num D S x s (D.pick j) = x.X (s,j) + ∑ l, x.B l * S.F s l (D.pick j) := by
  unfold inverse at hi
  rw [decide_eq_true_eq] at hi
  rw [num,takeX,(hi _ j).mpr rfl]
  rfl

theorem falseAlias (i k : Field) (ne : i ≠ k) (j : Fin D.k)
    (a : S.inv i = some j) (b : S.inv k = some j) : inverse D S ≠ true := by
  unfold inverse
  rw [Ne,decide_eq_true_eq]
  exact fun e => ne (((e i j).mp a).trans ((e k j).mp b).symm)

theorem empty (hl : D.l = 0) (i : Field) :
    num D S x s i = takeX D S x s i := by
  have : IsEmpty (Fin D.l) := ⟨fun j => by have := j.isLt; omega⟩
  simp [num]

theorem stale (j : Column D) (bad : V.C s j ≠ word V.t (coeff D S s j)) :
    constants D S L V ≠ true := by
  simp only [constants,PayCheck.all_sites,Bool.and_eq_true,colOK,decide_eq_true_eq,Ne]
  exact fun ok => bad ((ok s).1 j)

theorem tight (i : Field) (h : base (V.t+1) ≤
    bound (caps D L s) (fun j => coeff D S s j i) + V.wc * base S.h) :
    constants D S L V ≠ true := by
  intro ok
  have e := (Bool.and_eq_true_iff.mp (PayCheck.all_sites.mp ok s)).2
  unfold room at e
  rw [decide_eq_true_eq] at e
  exact (e i).not_ge h

end ReadZ

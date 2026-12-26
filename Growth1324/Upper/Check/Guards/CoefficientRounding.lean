import Growth1324.Upper.Check.Guards.VectorTest

open Assembly FreeRound ExactGap Graph.Binding.Mask
namespace Coefficient

structure Policy where
  width : ℕ
  offset : ℤ

def tick : ℚ := 1 / (U : ℚ)

def budget (P : Policy) (f : Row) (j : Field) : ℚ :=
  if j = 0 then -price P.offset
  else if j.val < P.width then |f j| * (tick / 2) else 0

def siteOK (P : Policy) (f : Row) :=
  decide (0 < P.width ∧ P.width ≤ 20 ∧ f 0 = 1 ∧
    (∀ j : Field, 20 ≤ j.val → 0 ≤ f j) ∧ (∑ j, budget P f j) ≤ 0)

def ceilingOK (x y : ℚ) := decide (x ≤ y ∧ y < x + tick)
def nearestOK (x y : ℚ) := decide (-(tick/2) ≤ x-y ∧ x-y < tick/2)

/-- The row `x` is rational. The test decodes the stored vector and, at field zero, the integer policy offset. -/
def fieldOK (P : Policy) (x : Row) (w : Vec) (j : Field) :=
  if j = 0 then ceilingOK (x j + price P.offset) (unpack w j)
  else if j.val < P.width then nearestOK (x j) (unpack w j)
  else if j.val < 20 then decide (x j = 0 ∧ w j = 0)
  else ceilingOK (x j) (unpack w j)

def roundedOK (P : Policy) (x : Row) (w : Vec) :=
  PayCheck.every (fieldOK P x w)

theorem field_bound {P : Policy} {f x : Row} {w : Vec} (s : siteOK P f = true)
    (j : Field) (h : fieldOK P x w j = true) :
    f j * x j - f j * unpack w j ≤ budget P f j := by
  unfold siteOK at s
  obtain ⟨_,_,one,nonneg,_⟩ := of_decide_eq_true s
  unfold fieldOK at h
  unfold budget
  by_cases hz : j = 0
  · subst j
    rw [ite_eq_left rfl,ceilingOK] at h
    rw [ite_eq_left rfl,one,one_mul,one_mul]
    linarith only [(of_decide_eq_true h).1]
  rw [ite_eq_right hz] at h ⊢
  by_cases ha : j.val < P.width
  · rw [ite_eq_left ha,nearestOK] at h
    obtain ⟨lo,hi⟩ := of_decide_eq_true h
    rw [ite_eq_left ha,← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨lo,hi.le⟩) (abs_nonneg _)
  rw [ite_eq_right ha] at h ⊢
  by_cases hp : j.val < 20
  · rw [ite_eq_left hp] at h
    obtain ⟨a,b⟩ := of_decide_eq_true h
    simp [a,unpack,b,price]
  rw [ite_eq_right hp,ceilingOK] at h
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (of_decide_eq_true h).1
    (nonneg j (Nat.le_of_not_lt hp)))

theorem round_bound {P : Policy} {f x : Row} {w : Vec} (s : siteOK P f = true)
    (h : roundedOK P x w = true) : eval f x ≤ eval f (unpack w) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => field_bound s j (PayCheck.all_sites.mp h j))
  unfold siteOK at s
  rw [Finset.sum_sub_distrib] at hsum
  exact sub_nonpos.mp (hsum.trans (of_decide_eq_true s).2.2.2.2)

variable {n : ℕ} (b : PayCheck.Book n) (P : Policy) (D : Tier n) (v : Block D)
  (E : Expansion D) (p : Plan) (c : ℕ)

def sites := PayCheck.every fun i : Fin n => siteOK P (unpack (b.φ i))

def store :=
  PayCheck.every fun s : Fin 8 => decide (Used p c s.val →
    roundedOK P (result D v E (Floor.cap s.val)) (b.out c s.val) = true)

theorem storage (hs : sites b P = true) (hb : basis b D E = true)
    (h : store b P D v E p c = true) :
    storageOK p c (resultQ b D v) (PayCheck.outputQ b c) = true := by
  apply decide_eq_true
  intro s used i
  rw [← eval_result b D v E hb,PayCheck.outputQ,← eval_word]
  exact round_bound (PayCheck.all_sites.mp hs i)
    (of_decide_eq_true (PayCheck.all_sites.mp h s) used)

end Coefficient

import Growth1324.Upper.Check.Rows.Blocks.DyadicBlock

open Packed Coefficient
namespace BlockZ

def index (i : ℕ) : Field := if h : i < 26 then ⟨i,h⟩ else 0
def word (t : ℕ) (x : FreeRound.Vec) := pack (t+1) 26 fun i => x (index i)
def rowTest (P : Policy) (t r : ℕ) (v : ℤ) (w : FreeRound.Vec) :=
  decide (∀ j, pad P j → w j = 0) &&
  test (v + (-base (r+1)) * word t w + word t (lo P r))
    (bias t 26) (mask t 26 (fun _ => true) (fun i => bits P r (index i)))
    (target t 26 (fun _ => true))

def error (P : Policy) (r : ℕ) (n w : FreeRound.Vec) (j : Field) :=
  n j - w j * base (r+1) + lo P r j

theorem linearError (P : Policy) (t r k : ℕ) (n w : FreeRound.Vec) :
    pack (t+1) k (fun i => n (index i)) + (-base (r+1)) *
    pack (t+1) k (fun i => w (index i)) + pack (t+1) k (fun i => lo P r (index i)) =
    pack (t+1) k (fun i => error P r n w (index i)) := by
  rw [← pack_mul,← pack_add,← pack_add]
  apply pack_eq
  intro i _
  unfold error
  ring

theorem allFields {P : Policy} {r : ℕ} {n w : FreeRound.Vec} :
    ((∀ j, pad P j → w j = 0) ∧
      ∀ i, i < 26 → true = true → inside (bits P r (index i)) (error P r n w (index i))) ↔
      roundedOK P (fun i => scaled (r+1) (n i)) w = true := by
  rw [roundedOK,PayCheck.all_sites]
  constructor
  · rintro ⟨a,b⟩ j
    apply (field P r n w j).mpr
    exact ⟨a j,by simpa [index,j.isLt,error] using b j.val j.isLt rfl⟩
  intro a
  exact ⟨fun j => ((field P r n w j).mp (a j)).1,
    fun i _ _ => ((field P r n w (index i)).mp (a _)).2⟩

theorem rowMask {P : Policy} {t r k : ℕ} {n w : FreeRound.Vec}
    (hw : r+1 ≤ t) (fit : ∀ j, |error P r n w j| < base t) :
    test (pack (t+1) k (fun i => n (index i)) + (-base (r+1)) *
      pack (t+1) k (fun i => w (index i)) + pack (t+1) k (fun i => lo P r (index i)))
      (bias t k) (mask t k (fun _ => true) (fun i => bits P r (index i)))
      (target t k (fun _ => true)) = true ↔
    ∀ i, i < k → true = true → inside (bits P r (index i)) (error P r n w (index i)) := by
  exact (range (fun _ => true) (fun i => bits P r (index i)) (linearError P t r k n w)
    (fun i _ => fit (index i)) (fun i _ _ => by unfold bits; split <;> omega)).2

theorem rowSpec {P : Policy} {t r : ℕ} {v : ℤ} {n w : FreeRound.Vec}
    (hv : v = word t n) (hw : r+1 ≤ t)
    (fit : ∀ j, |error P r n w j| < base t) :
    rowTest P t r v w = true ↔ roundedOK P (fun i => scaled (r+1) (n i)) w = true := by
  subst v
  exact Bool.and_eq_true_iff.trans ((and_congr (iff_of_eq (decide_eq_true_eq (p := ∀ j, pad P j → w j = 0)))
    (rowMask (k := 26) hw fit)).trans allFields)

variable {J : Type} [Fintype J]

def lin (x : J → ℤ) (A : J → FreeRound.Vec) : FreeRound.Vec :=
  fun i => ∑ j, x j * A j i

def dot (x c : J → ℤ) := ∑ j, x j * c j

theorem packSum (s n : ℕ) (f : J → Packed.Vec) :
    (∑ j, pack s n (f j)) = pack s n (fun i => ∑ j, f j i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,Finset.sum_add_distrib,← Finset.mul_sum,ih (fun j i => f j (i+1))]

theorem dotSpec (s n : ℕ) (x : J → ℤ) (f : J → Packed.Vec) :
    dot x (fun j => pack s n (f j)) = pack s n (fun i => ∑ j, x j * f j i) := by
  simpa only [pack_mul,dot] using packSum s n (fun j i => x j * f j i)

def colOK (t : ℕ) (c : J → ℤ) (A : J → FreeRound.Vec) :=
  decide (∀ j, c j = word t (A j))

def bound (cap : J → ℤ) (a : J → ℤ) := ∑ j, cap j * |a j|

theorem dotBound {x cap : J → ℤ} (hx : ∀ j, |x j| ≤ cap j) (a : J → ℤ) :
    |dot x a| ≤ bound cap a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

/-- Static envelope. The expensive per-field bound does not depend on a block. -/
def rowRoom (P : Policy) (t r : ℕ) (cap : J → ℤ) (wc : ℤ) (A : J → FreeRound.Vec) :=
  decide (r+1 ≤ t ∧ ∀ i, bound cap (fun j => A j i) + wc * base (r+1) + |lo P r i| < base t)

theorem rowLin {P : Policy} {t r : ℕ} {x cap c : J → ℤ} {wc : ℤ}
    {A : J → FreeRound.Vec} {w : FreeRound.Vec}
    (hc : colOK t c A = true) (hr : rowRoom P t r cap wc A = true)
    (hx : ∀ j, |x j| ≤ cap j) (hw : ∀ i, |w i| ≤ wc) :
    rowTest P t r (dot x c) w = true ↔
    roundedOK P (fun i => scaled (r+1) (lin x A i)) w = true := by
  obtain ⟨size,fit⟩ := of_decide_eq_true hr
  apply rowSpec _ size
  · intro i
    apply lt_of_le_of_lt _ (fit i)
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_sub _ _).trans (add_le_add (dotBound hx (fun j => A j i)) ?_)) le_rfl
    rw [abs_mul,abs_of_pos (base_pos _)]
    exact mul_le_mul_of_nonneg_right (hw i) (base_pos _).le
  rw [show c = fun j => word t (A j) from funext (of_decide_eq_true hc)]
  exact dotSpec (t+1) 26 x (fun j i => A j (index i))

end BlockZ

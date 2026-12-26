module

public import Growth1324.Lower.JoiningCell.TransferBound
public import Growth1324.Lower.MarkedPairs.ScoredPaths

/-! # Realizing a finite family of forest path estimates

First fix the two exterior vectors. A common finite size set pays
at least half of every required forest sum. Extending the vectors
by zero preserves the exterior mass. The factor of two changes the
boundary constant only, independently of the repetition count.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

variable {g k r t : ℕ} {root B C W x y : ℝ}

def zeroRow : Endpoint.Rows where
  paid _ := False
  mass _ := 0
  x _ := 0
  y _ := 0
  step _ _ := 0
  mass_nn _ := le_rfl
  step_nn _ _ := le_rfl
  flow := by simp
  first := by simp
  second := by simp

def blank (h : 0 ≤ y) : Paths r t k B 0 y where
  a := zeroRow
  b := zeroRow
  table := {
    K _ _ := 0
    left := by simp
    right := by simp
    test := by simp [zeroRow] }
  N := 0
  d := Fin.elim0
  w := Fin.elim0
  boundary _ := Fin.elim0
  nn i := Fin.elim0 i
  cover := by simp
  bn _ _ i := Fin.elim0 i
  split _ _ i := Fin.elim0 i
  fit := by intro j hj; simpa

def loosen {u : ℝ} (a : Paths r t k B x y) (h : y ≤ u) : Paths r t k B x u :=
  {a with fit := fun j hj ↦ (a.fit j hj).trans h}

def pad (s : Finset ℕ) (u : Transfer.Vector) : Transfer.Vector :=
  fun m p ↦ if m ∈ s then u m p else 0

theorem pad_mass {s t : Finset ℕ} (h : s ⊆ t) (z : ℝ) (u v : Transfer.Vector) :
    Transfer.mass z t (pad s u) (pad s v) = Transfer.mass z s u v := by
  have e (m : ℕ) (p : Cell m false) :
      Transfer.step z t (pad s v) m p = Transfer.step z s v m p := by
    unfold Transfer.step
    rw [← sum_subset h (f := fun n ↦ z^n * ∑ q : Cell n false,
      (multiplicity p q:ℝ) * pad s v n q) (by intro n _ hn; simp [pad,hn])]
    exact sum_congr rfl fun n hn ↦ by simp [pad,hn]
  unfold Transfer.mass
  simp_rw [e]
  symm
  refine (sum_congr rfl ?_).trans (sum_subset h ?_)
  · intro m hm
    simp [pad,hm]
  · intro m _ hm
    simp [pad,hm]

def need {m n : ℕ} (g : ℕ) (p : Cell m false) (q : Cell n false) :=
  joint (rate g) (profile p) (profile (Domino.mirror q))

theorem connector_nn (g : ℕ) (s : Finset ℕ) {m n : ℕ}
    (p : Cell m false) (q : Cell n false) : 0 ≤ Transfer.connector (rate g) s p q := by
  unfold Transfer.connector rate
  refine sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ ?_)
  positivity

theorem common (hr : SmallRoot g root) (s : Finset ℕ) :
    ∃ u : Finset ℕ, s ⊆ u ∧ ∀ m ∈ s, ∀ n ∈ s, ∀ (p : Cell m false) (q : Cell n false),
      need g p q ≤ 2 * Transfer.connector (rate g) u p q := by
  have he : ∀ᶠ u : Finset ℕ in atTop, ∀ m ∈ s, ∀ n ∈ s,
      ∀ (p : Cell m false) (q : Cell n false),
        need g p q ≤ 2 * Transfer.connector (rate g) u p q := by
    refine s.eventually_all.mpr fun m _ ↦ s.eventually_all.mpr fun n _ ↦
      eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦ ?_
    by_cases h : 0 < need g p q
    · filter_upwards [joint_connector p q hr (show need g p q / 2 < need g p q by linarith)]
        with u hu
      linarith
    exact Eventually.of_forall fun u ↦ (le_of_not_gt h).trans
      (mul_nonneg (by norm_num) (connector_nn g u p q))
  exact ((eventually_ge_atTop s).and he).exists

structure ForestBlock (g : ℕ) (W B C : ℝ) (k r t : ℕ) where
  sizes : Finset ℕ
  left : Transfer.Vector
  right : Transfer.Vector
  ln : ∀ m ∈ sizes, ∀ p, 0 ≤ left m p
  rn : ∀ m ∈ sizes, ∀ p, 0 ≤ right m p
  large : (W^2)^r ≤ Transfer.mass (rate g) sizes left right
  links : ∀ m ∈ sizes, ∀ n ∈ sizes, ∀ p q,
    Paths r t k B (right m p * left n q) (C * need g p q)

theorem ForestBlock.realize (hr : SmallRoot g root) (hc : 0 ≤ C)
    (a : ForestBlock g W B C k r t) :
    Nonempty (Block (rate g) W B (C*2) k r t) := by
  obtain ⟨u,hu,fit⟩ := common hr a.sizes
  refine ⟨⟨u,pad a.sizes a.left,pad a.sizes a.right,?_,?_,?_,?_⟩⟩
  · intro m _ p
    unfold pad
    split
    · exact a.ln m ‹_› p
    · exact le_rfl
  · intro m _ p
    unfold pad
    split
    · exact a.rn m ‹_› p
    · exact le_rfl
  · rw [pad_mass hu]; exact a.large
  intro m _ n _ p q
  have nn := mul_nonneg (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 2)) (connector_nn g u p q)
  by_cases hm : m ∈ a.sizes
  · by_cases hn : n ∈ a.sizes
    · simp only [pad,ite_eq_left hm,ite_eq_left hn]
      exact loosen (a.links _ hm _ hn p q)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (fit _ hm _ hn p q) hc)
    · simp only [pad,ite_eq_right hn,mul_zero]; exact blank nn
  · simp only [pad,ite_eq_right hm,zero_mul]; exact blank nn

end
end Domino.Checker.Direct.Cuts

module

public import Growth1324.Lower.DecoratedStacks
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! Positive sums over realizations. A fiber includes all preimages, even when
the map forgets order data or the positions of cuts. -/
namespace Growth1324.Lower.BlockRenewal
open scoped ENNReal
noncomputable section
variable {A B C : Type}

abbrev Fiber (f : A → B) (b : B) := {a // f a = b}

def mass (f : A → B) (w : A → ℝ≥0∞) (b : B) : ℝ≥0∞ :=
  ∑' a : Fiber f b, w a.val

def pay (w : A → ℝ≥0∞) (l : List A) : ℝ≥0∞ := (l.map w).prod

theorem pay_cons (w : A → ℝ≥0∞) (a : A) (l : List A) :
    pay w (a :: l) = w a * pay w l := rfl

theorem pay_append (w : A → ℝ≥0∞) (l k : List A) :
    pay w (l ++ k) = pay w l * pay w k := by simp [pay]

theorem pay_mono {w v : A → ℝ≥0∞} (h : w ≤ v) (l : List A) : pay w l ≤ pay v l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact mul_le_mul (h a) ih zero_le zero_le

theorem mass_total (f : A → B) (w : A → ℝ≥0∞) :
    ∑' b, mass f w b = ∑' a, w a := tsum_fiberwise w f

theorem mass_test (f : A → B) (w : A → ℝ≥0∞) (v : B → ℝ≥0∞) :
    ∑' b, mass f w b * v b = ∑' a, w a * v (f a) := by
  rw [← mass_total f (fun a => w a * v (f a))]
  apply tsum_congr
  intro b
  rw [mass, mass, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by rw [a.property]

theorem mass_point (f : A → B) (w : A → ℝ≥0∞) (b : B) :
    mass f w b = ∑' a, w a * (open Classical in if f a = b then 1 else 0) := by
  classical
  rw [← mass_test f w (fun c => if c = b then 1 else 0)]
  simp

theorem mass_mono (f : A → B) {w v : A → ℝ≥0∞} (h : w ≤ v) :
    mass f w ≤ mass f v := fun _ => tsum_le_tsum fun a => h a.val

theorem mass_comp (g : B → C) (f : A → B) (w : A → ℝ≥0∞) :
    mass g (mass f w) = mass (g ∘ f) w := by
  classical
  funext c
  rw [mass_point, mass_point (g ∘ f)]
  exact mass_test f w (fun b => if g b = c then 1 else 0)

theorem mass_inj {f : A → B} (h : Function.Injective f) {w : A → ℝ≥0∞}
    {v : B → ℝ≥0∞} (le : ∀ a, w a ≤ v (f a)) : mass f w ≤ v := by
  intro b
  by_cases e : Nonempty (Fiber f b)
  · obtain ⟨a⟩ := e
    have : Subsingleton (Fiber f b) := ⟨fun x y =>
      Subtype.ext (h (x.property.trans y.property.symm))⟩
    rw [mass, tsum_eq_single a (fun x ne => (ne (Subsingleton.elim x a)).elim)]
    exact (le a.val).trans_eq (congrArg v a.property)
  · have : IsEmpty (Fiber f b) := not_nonempty_iff.mp e
    rw [mass, tsum_empty]
    exact zero_le

theorem mass_nil {f : List A → B} {b : B} (e : ∀ l, f l = b ↔ l = [])
    (w : A → ℝ≥0∞) : mass f (pay w) b = 1 := by
  let z : Fiber f b := ⟨[], (e []).mpr rfl⟩
  rw [mass, tsum_eq_single z]
  · rfl
  · exact fun x ne => (ne (Subtype.ext ((e _).mp x.property))).elim

theorem mass_cons {f : List A → B} {b c : B} {P : A → Prop}
    (e : ∀ a l, f (a :: l) = b ↔ P a ∧ f l = c) (ne : f [] ≠ b)
    (w : A → ℝ≥0∞) :
    mass f (pay w) b = (∑' a : Subtype P, w a.val) * mass f (pay w) c := by
  let g : Subtype P × Fiber f c → Fiber f b := fun q =>
    ⟨q.1.val :: q.2.val, (e _ _).mpr ⟨q.1.property, q.2.property⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      have eq := List.cons.inj (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext eq.1) (Subtype.ext eq.2)
    · rintro ⟨(_ | ⟨a,l⟩), h⟩
      · exact (ne h).elim
      · exact ⟨(⟨a, ((e a l).mp h).1⟩, ⟨l, ((e a l).mp h).2⟩), rfl⟩
  rw [mass, ← (Equiv.ofBijective g bij).tsum_eq, tsum_prod']
  change (∑' a : Subtype P, ∑' l : Fiber f c, w a.val * pay w l.val) = _
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mass]

theorem mass_map (f : A → B) (w : A → ℝ≥0∞) :
    mass (List.map f) (pay w) = pay (mass f w) := by
  funext l
  induction l with
  | nil => exact mass_nil (by simp) w
  | cons b l ih =>
    rw [pay_cons, ← ih]
    exact mass_cons (P := fun a => f a = b) (by simp) (by simp) w

theorem mass_length (w : A → ℝ≥0∞) (n : ℕ) :
    mass List.length (pay w) n = (∑' a, w a) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact mass_nil (by simp) w
  | succ n ih =>
    rw [pow_succ', ← ih, mass_cons (P := fun _ => True) (c := n) (by simp) (by simp)]
    rw [← (Equiv.subtypeUnivEquiv (p := fun _ : A => True) (fun _ => trivial)).tsum_eq w]
    rfl

theorem all_lengths (w : A → ℝ≥0∞) : ∑' l, pay w l = (1 - ∑' a, w a)⁻¹ := by
  rw [← mass_total List.length]
  simp only [mass_length, ENNReal.tsum_geometric]

theorem all_lengths_lt_top (w : A → ℝ≥0∞) :
    (∑' l, pay w l) < ∞ ↔ (∑' a, w a) < 1 := by
  rw [← mass_total List.length]
  simp only [mass_length, tsum_geometric_lt_top]

end
end Growth1324.Lower.BlockRenewal

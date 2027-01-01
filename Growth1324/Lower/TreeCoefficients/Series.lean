module

public import Growth1324.Lower.TreeCoefficients.Mass
public import Growth1324.Lower.TreeCoefficients.Lowering

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Finset
open scoped Classical
noncomputable section

def wt (p : ℝ) (d : Draw) := (p^2)^size d.forest
def term (p : ℝ) (P : Draw → Prop) (d : Draw) := if P d then wt p d else 0
def z (p : ℝ) (A D : Forest) := term p (fun d => d.X = A ∧ d.Y = D)
def aug (p : ℝ) (P : Parts) (D : Forest) := term p (fun d => d.parts = P ∧ d.Y = D)
def Z (p : ℝ) (A D : Forest) := ∑' d, z p A D d
def E (p : ℝ) (P : Parts) (D : Forest) := ∑' d, aug p P D d

variable {p : ℝ}

theorem term_nn (p : ℝ) (P : Draw → Prop) : 0 ≤ term p P := by
  intro d
  change 0 ≤ term p P d
  unfold term wt
  split <;> positivity

theorem fixed_bound (hp : 0 < p) (hq : p < 1/2) {P : Draw → Prop} {k : ℕ}
    (h : ∀ d, P d → d.degree = k) (s : Finset Draw) :
    (∑ d ∈ s, term p P d) ≤ 2 / ((1/2 - p)/p)^k := by
  let t := (1/2 - p)/p
  have ht : 0 < t := div_pos (sub_pos.mpr hq) hp
  have he : p*t+p = 1/2 := by
    rw [show p*t = 1/2 - p by unfold t; exact mul_div_cancel₀ _ hp.ne']
    ring
  apply (le_div_iff₀ (pow_pos ht k)).mpr
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (Draw.bound_mass ht.le he s)
  intro d _
  by_cases hd : P d
  · simp [term, hd, wt, Draw.mass, h d hd, t]
  · rw [term, ite_eq_right hd, zero_mul]
    exact Draw.mass_nn ht.le d

theorem sum_Z (hp : 0 < p) (hq : p < 1/2) (A D : Forest) :
    HasSum (z p A D) (Z p A D) :=
  (summable_of_sum_le (term_nn p (fun d => d.X = A ∧ d.Y = D))
    (fixed_bound hp hq (k := size A + size D) fun d h => by
      rw [Draw.degree, h.1, h.2])).hasSum

theorem sum_E (hp : 0 < p) (hq : p < 1/2) (P : Parts) (D : Forest) :
    HasSum (aug p P D) (E p P D) :=
  (summable_of_sum_le (term_nn p (fun d => d.parts = P ∧ d.Y = D))
    (fixed_bound hp hq (k := size (P.1 ++ P.2) + size D) fun d h => by
      rw [Draw.degree, Draw.read, h.1, h.2])).hasSum

theorem zero_bound (hp : 0 < p) (hq : p < 1/2) : Z p [] [] ≤ 2 := by
  apply Real.tsum_le_of_sum_le (term_nn p (fun d => d.X = [] ∧ d.Y = []))
  intro s
  simpa using fixed_bound hp hq (P := fun d => d.X = [] ∧ d.Y = []) (k := 0)
    (fun d h => by rw [Draw.degree, h.1, h.2]; rfl) s

def cut (A : Forest) (e : ℕ) : Parts := (A.take e, A.drop e)

theorem cut_iff (A : Forest) (P : Parts) {e : ℕ} (he : e ≤ A.length) :
    P = cut A e ↔ P.1 ++ P.2 = A ∧ P.1.length = e := by
  constructor
  · rintro rfl
    simp [cut, Nat.min_eq_left he]
  · rintro ⟨rfl,rfl⟩
    simp [cut]

theorem forget (hp : 0 < p) (hq : p < 1/2) (A D : Forest) :
    (∑ e ∈ range (A.length+1), E p (cut A e) D) = Z p A D := by
  have hs := hasSum_sum (s := range (A.length+1))
    (fun e _ => sum_E hp hq (cut A e) D)
  refine HasSum.unique (hs.congr_fun ?_) (sum_Z hp hq A D)
  intro d
  symm
  calc
    _ = ∑ e ∈ range (A.length+1), if e = d.parts.1.length then z p A D d else 0 := by
      apply sum_congr rfl
      intro e he
      simp only [aug, term, cut_iff A d.parts (Nat.le_of_lt_succ (mem_range.mp he)), ← d.read]
      by_cases h : e = d.parts.1.length
      · simp [h, z, term]
      · simp [h, Ne.symm h]
    _ = z p A D d := by
      by_cases h : d.X = A
      · have hl : d.parts.1.length ≤ A.length := by
          rw [← h, d.read, List.length_append]; omega
        exact sum_ite_eq_of_mem' _ _ (fun _ => z p A D d)
          (mem_range.mpr (Nat.lt_succ_of_le hl))
      · simp [z, term, h]

end
end Growth1324.Lower.TreeCoefficients

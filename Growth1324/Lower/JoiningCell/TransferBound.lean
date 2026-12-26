module

public import Growth1324.Lower.JoiningCell.GapSchedules
public import Growth1324.Lower.JoiningCell.EndpointScores

/-! # Forest estimates fit the permutation transfer

Every forest contributes one distinct middle cell. The two independent
placement injections lower-bound its two multiplicities. A strict lower
estimate of the infinite sum therefore holds at a finite size cutoff.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Forest Finset Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm

abbrev Middle := Σ n, Cell n false

def middle (f : Forest) : Middle := ⟨nodes f,cell f.mirror (nodes_mirror f)⟩

private theorem sigma_cell {f h : Forest} {i j : ℕ} (ef : nodes f = i) (eh : nodes h = j)
    (e : (⟨i,cell f ef⟩ : Middle) = ⟨j,cell h eh⟩) : f = h := by
  obtain ⟨rfl,he⟩ := Sigma.mk.inj e
  exact cell_inj (eq_of_heq he)

theorem middle_inj : Function.Injective middle := by
  intro f h e
  have hh := sigma_cell (nodes_mirror f) (nodes_mirror h) e
  simpa using congrArg Forest.mirror hh

variable {g m n : ℕ} {r z x : ℝ} (p : Cell m false) (q : Cell n false)

def summand (p : Cell m false) (q : Cell n false) (z : ℝ) (f : Forest) :=
  z^nodes f * (allAt (profile p) f.mirror:ℝ) * allAt (profile (Domino.mirror q)) f

theorem finite_le (hz : 0 ≤ z) {s : Finset Forest} {t : Finset ℕ}
    (ht : ∀ f ∈ s, nodes f ∈ t) :
    ∑ f ∈ s, summand p q z f ≤ Transfer.connector z t p q := by
  let weight := fun a : Middle ↦
    z^a.1 * ((multiplicity p a.2:ℝ) * multiplicity a.2 q)
  have eq : Transfer.connector z t p q =
      ∑ a ∈ t.sigma (fun k ↦ (univ : Finset (Cell k false))), weight a := by
    rw [sum_sigma]
    simp only [Transfer.connector,weight,mul_sum]
  rw [eq]
  apply sum_le_sum_of_injOn middle middle_inj.injOn
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨ht _ hf,mem_univ _⟩
  · intro f _
    simp only [summand,weight,middle,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      (pow_nonneg hz _)
    · exact_mod_cast all_le p (nodes_mirror f)
    · rw [Domino.mirror_count,cell_mirror f rfl,Domino.mirror_twice]
      exact_mod_cast all_le (Domino.mirror q) (f := f) rfl
  · intro a _ _
    unfold weight
    positivity

theorem eventual_connector (hr : SmallRoot g r)
    (hx : x < (Values.solution g r).total (profile p) (profile (Domino.mirror q)) / unit) :
    ∀ᶠ t : Finset ℕ in atTop, x < Transfer.connector (rate g) t p q := by
  have h : HasSum (summand p q (rate g))
      ((Values.solution g r).total (profile p) (profile (Domino.mirror q)) / unit) :=
    joint_sum hr (profile_whole p).1 (profile_whole _)
  obtain ⟨s,hs⟩ := (h.eventually (lt_mem_nhds hx)).exists
  filter_upwards [eventually_ge_atTop (s.image nodes)] with t ht
  exact lt_of_lt_of_le hs (finite_le p q (div_nonneg unit_pos.le (Nat.cast_nonneg _))
    fun f hf ↦ ht (mem_image_of_mem nodes hf))

theorem joint_connector (hr : SmallRoot g r)
    (hx : x < joint (rate g) (profile p) (profile (Domino.mirror q))) :
    ∀ᶠ t : Finset ℕ in atTop, x < Transfer.connector (rate g) t p q := by
  apply eventual_connector p q hr
  rwa [← (joint_sum hr (profile_whole p).1 (profile_whole (Domino.mirror q))).tsum_eq]

end
end Domino.Checker.Direct.Cuts

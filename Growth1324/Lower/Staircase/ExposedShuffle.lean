module

public import Growth1324.Shared.Limit
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin

/-! # Shuffling a new cell into the exposed end of a staircase -/
@[expose] public section
namespace Domino
open Finset
noncomputable section
variable {m n k : ℕ}

/-- Positions available to the new cell and the previous exposed cell. -/
def window (m n k : ℕ) : Finset (Fin (m+n)) :=
  univ.filter fun i ↦ i.val < m+k

/-- Choose positions for the new cell, leaving the others in order. -/
abbrev Shuffle (m n k : ℕ) := ↥((window m n k).powersetCard m)

theorem window_card (h : k ≤ n) : (window m n k).card = m+k := by
  have e : (window m n k).map Fin.valEmbedding = range (m+k) := by
    ext i
    simp only [mem_map, window, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨j,hj,he⟩ ↦ he ▸ hj, fun hi ↦ ⟨⟨i, by omega⟩,hi,rfl⟩⟩
  rw [← card_map (f := Fin.valEmbedding), e, card_range]

theorem shuffle_card (h : k ≤ n) :
    Fintype.card (Shuffle m n k) = (m+k).choose m := by
  rw [Fintype.card_coe, card_powersetCard, window_card h]

namespace Shuffle
variable (s : Shuffle m n k)

theorem size : s.val.card = m := (mem_powersetCard.mp s.property).2

theorem rest : s.valᶜ.card = n := by
  rw [card_compl, Fintype.card_fin, size, Nat.add_sub_cancel_left]

/-- Placement of the blue vertices in their own order. -/
def blue := s.val.orderEmbOfFin s.size

/-- Placement of all previous vertices in their own order. -/
def red := s.valᶜ.orderEmbOfFin s.rest

theorem blue_mem (i : Fin m) : s.blue i ∈ s.val := orderEmbOfFin_mem _ _ _

theorem red_out (i : Fin n) : s.red i ∉ s.val :=
  mem_compl.mp (orderEmbOfFin_mem _ _ _)

/-- A red vertex preceding a blue vertex lies in the exposed cell. -/
theorem exposed (h : k ≤ n) {i : Fin n} {j : Fin m} (e : s.red i < s.blue j) :
    i.val < k := by
  have sub := (mem_powersetCard.mp s.property).1
  have hj := (mem_filter.mp (sub (s.blue_mem j))).2
  have inc : (Iic i).map s.red.toEmbedding ⊆ window m n k \ s.val := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    have lt := lt_of_le_of_lt (s.red.monotone (mem_Iic.mp ha)) e
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.lt_trans lt hj⟩, s.red_out a⟩
  have c := card_le_card inc
  rw [card_map, Fin.card_Iic, card_sdiff_of_subset sub, window_card h, size] at c
  omega

/-- Insert a cell and switch the two coordinates. Both coordinates use
increasing ranks, with the value coordinate numbered from the top. -/
def merge (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans (Equiv.ofBijective
    (Sum.elim (s.blue ∘ p) (s.red ∘ q.symm)) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simp⟩
      rintro (a|a) (b|b) e
      · exact congrArg _ ((s.blue.injective.comp p.injective) e)
      · change s.blue (p a) = s.red (q.symm b) at e
        exact (s.red_out _ (e ▸ s.blue_mem (p a))).elim
      · change s.red (q.symm a) = s.blue (p b) at e
        exact (s.red_out _ (e.symm ▸ s.blue_mem (p b))).elim
      · exact congrArg _ ((s.red.injective.comp q.symm.injective) e)))

variable (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))

theorem left (i : Fin m) : s.merge p q (Fin.castAdd n i) = s.blue (p i) := by
  simp [merge]

theorem right (i : Fin n) : s.merge p q (Fin.natAdd m i) = s.red (q.symm i) := by
  simp [merge]

theorem recover : Set.range (fun i : Fin m ↦ s.merge p q (Fin.castAdd n i)) = ↑s.val := by
  simp only [left]
  rw [← Function.comp_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact range_orderEmbOfFin _ _

theorem unique {t : Shuffle m n k} {p' : Equiv.Perm (Fin m)} {q' : Equiv.Perm (Fin n)}
    (e : s.merge p q = t.merge p' q') : s = t ∧ p = p' ∧ q = q' := by
  have eq := s.recover p q
  rw [e, recover] at eq
  have st : s = t := Subtype.ext (coe_injective eq.symm)
  subst t
  refine ⟨rfl, Equiv.ext fun i ↦ s.blue.injective ?_, Equiv.symm_bijective.injective ?_⟩
  · rw [← s.left p q, ← s.left p' q', e]
  · apply Equiv.ext
    intro i
    apply s.red.injective
    rw [← s.right p q, ← s.right p' q', e]

end Shuffle
end
end Domino

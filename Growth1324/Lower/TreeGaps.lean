module

public import Growth1324.Lower.TreeGaps.Count
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Products of normalized weights for complete forest joins. -/
namespace Growth1324.Lower.TreeGaps
open Growth1324.Forest.Trace
noncomputable section

variable {F G A B C D : Forest} {s u v : Bits} {i j : Nat} {p : Pieces} {w : ℝ}

/-- Rank is measured before the event. The current tree occupies the ranks
from size A through size A + half a - 1 of its own subsequence. -/
def LastRank (F : Forest) (r : Nat) : Prop :=
  ∃ A a B, F = A ++ a :: B ∧ size A ≤ r ∧ r + 1 = size A + half a

theorem last_rank_iff : LastRank F i ↔ Boundary F (i+1) := by
  constructor
  · rintro ⟨A, a, B, rfl, _, eq⟩
    exact ⟨A ++ [a], B, by simp, by simpa [size] using eq⟩
  · rintro ⟨A, B, rfl, eq⟩
    have ne : A ≠ [] := by rintro rfl; exact Nat.succ_ne_zero i eq
    have e := List.dropLast_append_getLast ne
    refine ⟨A.dropLast, A.getLast ne, B, ?_, ?_⟩
    · rw [← List.singleton_append, ← List.append_assoc, e]
    · have h : size A = size A.dropLast + half (A.getLast ne) := by
        calc
          _ = size (A.dropLast ++ [A.getLast ne]) := congrArg size e.symm
          _ = _ := by simp [size]
      have := (tree_counts (A.getLast ne)).2.2
      omega

theorem gap_step_iff (hi : i < s.length) : GapStep F G s i ↔
    (s[i]? = some true ∧ LastRank F ((s.take i).count true) ∧
      ¬ Boundary G ((s.take i).count false)) ∨
    (s[i]? = some false ∧ LastRank G ((s.take i).count false) ∧
      ¬ Boundary F ((s.take i).count true)) := by
  rw [GapStep, List.getElem?_eq_getElem hi, ← List.take_concat_get' s i hi,
    last_rank_iff, last_rank_iff]
  cases s[i] <;> simp

theorem zero_side {x : Bool} (h : s.count x = 0) (n : Nat) :
    (s.take n).count x = 0 ∧ s[n]? ≠ some x := by
  have eq : (s.take n).count x + (s.drop n).count x = 0 := by
    rw [← List.count_append, List.take_append_drop, h]
  refine ⟨by omega, fun e => ?_⟩
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact List.count_eq_zero.mp h (List.getElem_mem hn)

theorem gaps_one_side (h : Join F G s) (e : F = [] ∨ G = []) : gaps F G s = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have ne : ¬ GapStep F G s n := by
    rw [gap_step_iff (Finset.mem_range.mp hn)]
    rcases e with rfl | rfl
    · obtain ⟨z, no⟩ := zero_side (show s.count true = 0 from h.1) n
      rintro (⟨a, _⟩ | ⟨_, _, b⟩)
      · exact no a
      · exact b (z.symm ▸ boundary_zero [])
    · obtain ⟨z, no⟩ := zero_side (show s.count false = 0 from h.2) n
      rintro (⟨_, _, b⟩ | ⟨a, _⟩)
      · exact b (z.symm ▸ boundary_zero [])
      · exact no a
  simp [tick, ne]

def weight (w : ℝ) (F G : Forest) (s : Bits) : ℝ :=
  w ^ k F G s / (w ^ F.length * w ^ G.length)

theorem weight_eq (hw : 0 < w) (h : Join F G s) :
    weight w F G s = (1 / w) ^ gaps F G s := by
  rw [weight, ← pow_add, ← k_add_gaps h, pow_add, div_mul_eq_div_div,
    div_self (pow_ne_zero _ hw.ne'), one_div_pow]

theorem gaps_append (h : Join A C u) (g : Join B D v) :
    gaps (A ++ B) (C ++ D) (u ++ v) = gaps A C u + gaps B D v := by
  have e := k_add_gaps (h.append g)
  rw [List.length_append, List.length_append, k_append h] at e
  have := k_add_gaps h
  have := k_add_gaps g
  omega

theorem weight_append (hw : 0 < w) (h : Join A C u) (g : Join B D v) :
    weight w (A ++ B) (C ++ D) (u ++ v) = weight w A C u * weight w B D v := by
  rw [weight_eq hw (h.append g), gaps_append h g, pow_add, weight_eq hw h, weight_eq hw g]

theorem Split.weight_mul (e : Split F G s j p) (hw : 0 < w) :
    weight w F G s = weight w p.x₁ p.y₁ p.front * weight w p.x₂ p.y₂ p.back := by
  obtain ⟨rfl, rfl, rfl, _, a, b⟩ := e
  exact weight_append hw a b

theorem weight_one_side (hw : 0 < w) (h : Join F G s) (e : F = [] ∨ G = []) :
    weight w F G s = 1 := by
  rw [weight_eq hw h, gaps_one_side h e, pow_zero]

theorem left_only (hw : 0 < w) (F : Forest) :
    ∃! s, Join F [] s ∧ Growth1324.Forest.Bundle.PartialTest (contour F [] s) ∧ weight w F [] s = 1 := by
  have h : Join F [] (List.replicate (size F) true) := left_join.mpr rfl
  exact ⟨_, ⟨h, legal_iff.mp (legal_one_side h (.inr rfl)), weight_one_side hw h (.inr rfl)⟩,
    fun _ e => left_join.mp e.1⟩

theorem right_only (hw : 0 < w) (G : Forest) :
    ∃! s, Join [] G s ∧ Growth1324.Forest.Bundle.PartialTest (contour [] G s) ∧ weight w [] G s = 1 := by
  have h : Join [] G (List.replicate (size G) false) := right_join.mpr rfl
  exact ⟨_, ⟨h, legal_iff.mp (legal_one_side h (.inl rfl)), weight_one_side hw h (.inl rfl)⟩,
    fun _ e => right_join.mp e.1⟩

theorem empty_join (hw : 0 < w) :
    Join [] [] [] ∧ Growth1324.Forest.Bundle.PartialTest (contour [] [] []) ∧ k [] [] [] = 0 ∧
    gaps [] [] [] = 0 ∧ weight w [] [] [] = 1 := by
  have h : Join [] [] [] := ⟨rfl, rfl⟩
  exact ⟨h, legal_iff.mp (legal_one_side h (.inl rfl)), by simp [k, tally],
    gaps_one_side h (.inl rfl), weight_one_side hw h (.inl rfl)⟩

end
end Growth1324.Lower.TreeGaps

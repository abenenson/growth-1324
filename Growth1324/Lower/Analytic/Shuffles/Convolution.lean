module

public import Growth1324.Lower.Analytic.Shuffles.CoefficientBound

/-! # Finite last-blue convolutions

`blue_table` splits an arbitrary marked coefficient by both colors.
`marked_table` keeps the internal marks of the inserted child list
separate from the new root and the old prefix.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Finset Weights Real
noncomputable section

theorem cuts_pairs (n : ℕ) (F : Pair → ℝ) :
    ∑ p ∈ choices n, F p.2 = ∑ p ∈ pairs n, F p := by
  refine sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨R,a,b⟩ h
    obtain ⟨hp,rfl⟩ := (choices_iff _ _ _ _).mp h
    exact (mem_pairs _ _).mpr ((nodes_join _ _).symm.trans hp)
  · rintro ⟨R,a,b⟩ h ⟨S,c,d⟩ k e
    change (a,b) = (c,d) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨_,rfl⟩ := (choices_iff _ _ _ _).mp h
    obtain ⟨_,rfl⟩ := (choices_iff _ _ _ _).mp k
    rfl
  rintro ⟨a,b⟩ h
  refine ⟨⟨a.join b, a, b⟩, (choices_iff _ _ _ _).mpr ⟨?_, rfl⟩, rfl⟩
  exact (nodes_join a b).trans ((mem_pairs _ _).mp h)

theorem pairs_product (n : ℕ) (F : Pair → ℝ) :
    ∑ p ∈ pairs n, F p =
      ∑ i ∈ range (n+1), ∑ a ∈ degree i, ∑ b ∈ degree (n-i), F (a,b) := by
  have top : ∀ p ∈ pairs n, nodes p.1 ∈ range (n+1) := by
    intro p hp
    rw [mem_pairs, size] at hp
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun p ↦ nodes p.1) top]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [← sum_product']
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext p
  simp only [mem_filter, mem_pairs, size, mem_product, degree_iff]
  omega

theorem blue_row (a b : Forest) (n : ℕ) (M : Obs) :
    row blueCount (grow a b) n M = ∑ i ∈ range (n+1),
      row allCount a i (fun c ↦ row blueCount b (n-i) (fun d ↦ M (c.join d))) := by
  let F (p : Pair) := mass p.1 * allCount a p.1 *
    (mass p.2 * blueCount b p.2 * M (p.1.join p.2))
  have eq : row blueCount (grow a b) n M = ∑ p ∈ choices n, F p.2 := by
    rw [row_apply, choices, sum_sigma]
    refine sum_congr rfl fun R _ ↦ ?_
    rw [blue_count, Nat.cast_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have e := (split_iff R p.1 p.2).mp (List.mem_toFinset.mp hp)
    rw [← e, mass_join, Nat.cast_mul]
    unfold F
    ring
  rw [eq, cuts_pairs, pairs_product]
  simp only [row_apply, mul_sum, F]

/-- Coefficient with fixed blue and red degrees and a blue statistic. -/
def table (N : Forest → Forest → ℕ) (i n : ℕ) (G M : Obs) :=
  ∑ f ∈ degree i, mass f.mirror * G f * row N f n M

theorem table_red (i n : ℕ) (G M : Obs) :
    table allCount i (n+1) G M =
      table blueCount i (n+1) G M + table allCount i n G (chosen.step 1 M) := by
  simp only [table, row_succ, mul_add, sum_add_distrib]

/-- Sum a two-argument blue statistic on the old prefix and the child list. -/
def glue (i n : ℕ) (F : Forest → Forest → ℝ) (M : Obs) :=
  ∑ p ∈ pairs i, mass p.1.mirror * mass p.2.mirror * F p.1 p.2 *
    ∑ j ∈ range (n+1), row allCount p.1 j
      (fun c ↦ row blueCount p.2 (n-j) (fun d ↦ M (c.join d)))

theorem blue_table (i n : ℕ) (G M : Obs) :
    table blueCount (i+1) n G M =
      glue i n (fun a b ↦ chosen.blue b * G (grow a b)) M := by
  rw [table, ← enumerate, glue, ← cuts_pairs]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [grow_mirror, mass, blue_row, Weights.blue]
  ring

theorem glue_add (i n : ℕ) (F H : Forest → Forest → ℝ) (M : Obs) :
    glue i n (fun a b ↦ F a b + H a b) M = glue i n F M + glue i n H M := by
  simp only [glue, mul_add, add_mul, sum_add_distrib]

variable {m : Menu} (t : Frozen m) (b : ℝ)

/-- All charges belonging to a list are assigned at its parent. -/
def toll (c : Forest) := b - log (chosen.blue c) + roots t c

theorem mark_grow (a c : Forest) :
    mark t b (grow a c) = mark t b a + mark t b c + toll t b c := by
  induction a with
  | nil => simp [grow, join, mark, events, toll, add_comm]
  | node u a _ ih =>
    change toll t b u + mark t b u + mark t b (grow a c) =
      toll t b u + mark t b u + mark t b a + mark t b c + toll t b c
    rw [ih]
    ring

theorem marked_table (i n : ℕ) (M : Obs) :
    table blueCount (i+1) n (mark t b) M =
      glue i n (fun a c ↦ chosen.blue c * mark t b a) M +
      glue i n (fun _ c ↦ chosen.blue c * mark t b c) M +
      glue i n (fun _ c ↦ chosen.blue c * toll t b c) M := by
  rw [blue_table]
  simp only [mark_grow, mul_add, glue_add]

end
end Domino.Motif.Eight

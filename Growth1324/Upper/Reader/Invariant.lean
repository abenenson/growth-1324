import Growth1324.Upper.Reader.LocalInequalities

open Contour Scan Bridge
namespace Invariant

open Floor

theorem deterministic {s es z z'} (h : Allowed s es z) (k : Allowed s es z') : z = z' := by
  induction h with
  | nil => cases k; rfl
  | emit a _ ih =>
    cases k with
    | emit b t =>
      cases Option.some.inj (a.symm.trans b)
      exact ih t
  | stop _ ih => cases k with | stop t => exact ih t
  | back _ ih => cases k with | back t => exact ih t

/-- Apply at any prefix, even while multiple floors are live. -/
theorem everyLevel {s es z ns nz} (h : TrueRun ns es nz)
    (a : List.Forall₂ Tracks ns s) (k : Allowed s es z) :
    List.Forall₂ Tracks nz z := by
  obtain ⟨x,t,u⟩ := simulate h a
  rw [deterministic k t]
  exact u

theorem exactHead {s es z ns m nz r} (h : TrueRun ns es (m::nz))
    (a : List.Forall₂ Tracks ns s) (k : Allowed s es (r::z)) (lt : r.val < 7) :
    r.val = m := by
  cases everyLevel h a k with
  | cons x _ => exact x.resolve_left lt.ne

/-- A free outer level survives every child return, even if the child was exact. -/
theorem outer {s es z} (h : Allowed s es z) (a : s.getLast? = some 7) :
    z.getLast? = some 7 := by
  induction h with
  | nil => exact a
  | @emit s r x t es z p _ ih =>
    apply ih
    cases s with
    | nil =>
      have e : r = 7 := Option.some.inj a
      subst r
      have y := Option.some.inj (p.symm.trans (Floor.saturated 7 t (by simp)).2)
      rw [y]
      rfl
    | cons => simpa only [List.getLast?_cons_cons] using a
  | stop _ ih => exact ih (by rw [List.getLast?_cons_cons]; exact a)
  | @back s r x es z _ ih =>
    apply ih
    cases s with
    | nil =>
      have e : r = 7 := by simpa using a
      rw [e,(absorbs x).1]
      rfl
    | cons => simpa only [List.getLast?_cons_cons] using a

theorem freeze {s es z} (h : Allowed s es z) (t : List R) :
    Allowed (s ++ t) es (z ++ t) := by
  induction h with
  | nil => exact .nil
  | emit a _ ih => exact .emit a ih
  | stop _ ih => exact .stop ih
  | back _ ih => exact .back ih

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α : ℚ}

theorem external {s es z} (h : Allowed s es z) (t : List R) (i : Fin n) :
    execute e b α es (s ++ t) i = execute e b α es s i := by
  rw [trace e b α (freeze h t),trace e b α h]

theorem positive (a : 0 ≤ α) (c : α ≤ 1) (es : List Event) (i : Fin n) :
    0 ≤ probability e b α es i := by
  induction es generalizing i with
  | nil => exact zero_le_one
  | cons ev es ih =>
    cases ev with
    | emit t =>
      rw [probability, weight]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr c)
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ b.lo _) (sub_nonneg.mpr (b.hi _).le))) (ih _)
    | stop => exact mul_nonneg a (ih i)
    | back => exact ih i

/-- The terminal condition can see the full original trace. Supplied finite
families may repeat traces. There is no normalization on either side. -/
theorem relaxSum {J : Type} (a : 0 ≤ α) (c : α ≤ 1) (m : ℕ) (i : Fin n)
    (F : Finset J) (events : J → List Event) (test : J → List ℕ → Prop)
    [∀ j, Decidable (∃ z, TrueRun [m] (events j) z ∧ test j z)]
    [∀ j, Decidable (∃ z, Allowed [7] (events j) z)] :
    (∑ j ∈ F, retained (∃ z, TrueRun [m] (events j) z ∧ test j z)
        (probability e b α (events j) i)) ≤
      ∑ j ∈ F, retained (∃ z, Allowed [7] (events j) z)
        (probability e b α (events j) i) := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ∃ z, TrueRun [m] (events j) z ∧ test j z
  · exact (relaxation e b α i m (events j) (test j) h).le
  rw [retained,ite_eq_right h,retained]
  split
  · exact positive e b a c _ _
  exact le_rfl

end Invariant

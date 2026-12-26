import Growth1324.Upper.Check.Numbering.Numbering

/-! Order specification independent of the count table. -/
open Contour
namespace SiteIndex

theorem indexLex {a h u v} (p : Path a h u) (q : Path a h v) (b : a+h ≤ 9)
    (lt : u < v) : index a h u < index a h v := by
  induction p generalizing v with
  | stop =>
    have ne : v ≠ [] := by rintro rfl; exact lt_irrefl _ lt
    exact Nat.pos_of_ne_zero (mt (encode q b _ le_rfl).2.1.mp ne)
  | @shut a h w p ih =>
    cases q with
    | stop => simp at lt
    | shut q =>
      rw [index,index,Nat.add_sub_cancel]
      exact Nat.add_lt_add_left (ih q (by omega) (List.cons_lt_cons_self.mp lt)) _
    | @rise a _ v ne q =>
      have low := (encode p (by omega) _ le_rfl).1
      have high := mt (encode q (by omega) _ le_rfl).2.1.mp ne
      rw [index,index,leftSucc,Nat.add_sub_cancel,Nat.add_sub_cancel]
      omega
  | @rise a h w _ _ ih =>
    cases q with
    | stop => simp at lt
    | shut =>
      simp [List.cons_lt_cons_iff] at lt
      exact False.elim ((by decide : ¬ true < false) lt)
    | rise _ q =>
      rw [index,index,Nat.add_sub_cancel]
      exact Nat.add_lt_add_left (ih q (by omega) (List.cons_lt_cons_self.mp lt)) _

theorem lex (i j : Site) : rank i < rank j ↔ word i < word j := by
  have forward (x y : Site) (lt : word x < word y) : rank x < rank y :=
    indexLex (valid x) (valid y) (by decide) lt
  refine ⟨fun h => ?_,forward i j⟩
  rcases lt_trichotomy (word i) (word j) with lt | eq | gt
  · exact lt
  · have e : rank i = rank j := Fin.ext (congrArg (index 9 0) eq)
    exact False.elim (h.ne e)
  exact False.elim (not_lt_of_ge h.le (forward j i gt))

/-- Strict sorting of exactly this many typed sites forces both order and coverage. -/
theorem sorted (f : Fin 16796 → Site) :
    StrictMono (fun i => word (f i)) ↔ f = unrank := by
  constructor
  · intro h
    have mono : StrictMono (fun i => rank (f i)) := fun _ _ lt => (lex _ _).mpr (h lt)
    funext i
    exact numbering.injective ((mono.apply_eq (x := i)).trans (rankUnrank i).symm)
  rintro rfl i j lt
  apply (lex _ _).mp
  rwa [rankUnrank,rankUnrank]

theorem inversion {f : Fin 16796 → Site} (bad : f ≠ unrank) :
    ∃ i j, i < j ∧ word (f j) ≤ word (f i) := by
  have h := mt (sorted f).mp bad
  unfold StrictMono at h
  push Not at h
  exact h

end SiteIndex

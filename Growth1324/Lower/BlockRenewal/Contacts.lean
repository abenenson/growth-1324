module

public import Growth1324.Lower.BlockRenewal.Primitive

@[expose] public section

/-! At a cut u | v the next X rank is the number of X's in u,
and the preceding Y rank is the number of Y's in u minus one.
Read X at the beginning of a run and Y at its end. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps DecoratedStacks
variable {D : Library} {d : Runs} {S L : Ends} {u v : Bits}

def Between (d : Runs) (u v : Bits) :=
  ∃ p q, d = p ++ q ∧ u = expand p ∧ v = expand q

theorem last_run (p : Runs) (b : Bool) (n : ℕ) :
    (expand (p ++ [(b,n)])).getLast? = some b := by
  rw [expand_last, List.replicate_succ', ← List.append_assoc]
  simp

theorem Track.classify (t : Track d S L) (e : expand d = u ++ v) :
    Between d u v ∨ ∃ b, u.getLast? = some b ∧ v.head? = some b ∧ ¬ L b (u.count b) := by
  induction d using List.reverseRecOn generalizing v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact Or.inl ⟨[],[],rfl,rfl,rfl⟩
  | append_singleton p r ih =>
    obtain ⟨b,n⟩ := r
    rw [expand_last] at e
    rcases List.append_eq_append_iff.mp e.symm with ⟨w,a,c⟩ | ⟨w,a,c⟩
    · have ew : expand p = u ++ w := a
      have ev : v = w ++ List.replicate (n+1) b := c
      rcases ih (t.before (List.prefix_append _ _)) ew with ⟨k,l,rfl,rfl,rfl⟩ | ⟨i,hi,hj,ne⟩
      · exact Or.inl ⟨k,l ++ [(b,n)],List.append_assoc _ _ _,rfl,by rw [expand_last, ev]⟩
      · right
        refine ⟨i,hi,?_,ne⟩
        rw [ev]
        cases w with
        | nil => cases hj
        | cons _ _ => exact hj
    · have eu : u = expand p ++ w := a
      have len := congrArg List.length c
      simp only [List.length_append, List.length_replicate] at len
      by_cases hw : w = []
      · subst w
        simp only [List.append_nil, List.nil_append] at eu c
        exact Or.inl ⟨p,[(b,n)],rfl,eu,by simp [expand, c]⟩
      by_cases hv : v = []
      · subst v
        rw [List.append_nil] at e
        exact Or.inl ⟨_,[],(List.append_nil _).symm,e.symm.trans (expand_last _ _ _).symm,rfl⟩
      have pw := List.length_pos_of_ne_nil hw
      have pv := List.length_pos_of_ne_nil hv
      have hwv : w ++ v = List.replicate (n+1) b := c.symm
      have ew : w = List.replicate w.length b :=
        List.eq_replicate_of_mem fun a ha =>
          (List.mem_replicate.mp (hwv ▸ List.mem_append_left v ha : a ∈ List.replicate (n+1) b)).2
      have ev : v = List.replicate v.length b :=
        List.eq_replicate_of_mem fun a ha =>
          (List.mem_replicate.mp (hwv ▸ List.mem_append_right w ha : a ∈ List.replicate (n+1) b)).2
      right
      refine ⟨b,?_,?_,?_⟩
      · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero pw.ne'
        rw [eu, ew, hi, List.replicate_succ', ← List.append_assoc]
        simp
      · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero pv.ne'
        rw [ev, hi, List.replicate_succ]
        rfl
      · rw [eu, List.count_append, ew, List.count_replicate_self]
        exact t.interior p b n List.prefix_rfl _ pw (by omega)

/-- At a Y X contact the expanded word has a run boundary. This
includes contacts formed by concatenating two complete pieces. -/
theorem contact (t : Track d S L) (e : expand d = u ++ v)
    (y : u.getLast? = some false) (x : v.head? = some true) : Between d u v := by
  rcases t.classify e with h | ⟨b,a,c,_⟩
  · exact h
  · simp [y,x] at a c
    simp_all

theorem root_cut (t : Track d S L) (e : expand d = u ++ v) {b : Bool}
    (sideAt : u.getLast? = some b ∨ v.head? = some b) (rootAt : L b (u.count b)) :
    Between d u v := by
  rcases t.classify e with h | ⟨i,a,c,ne⟩
  · exact h
  · have : i = b := sideAt.elim (fun e => Option.some.inj (a.symm.trans e))
      (fun e => Option.some.inj (c.symm.trans e))
    exact (ne (this.symm ▸ rootAt)).elim

theorem retained_X {F G : Forest} (t : Track d S (physical F G))
    (h : Marked S (bits d)) (e : expand d = u ++ v) (x : v.head? = some true) :
    Between d u v ↔ Boundary F (u.count true) ∨ u.getLast? = some false := by
  constructor
  · rintro ⟨p,q,rfl,rfl,rfl⟩
    cases q with
    | nil => cases x
    | cons r q =>
      obtain ⟨b,n⟩ := r
      rw [expand_cons] at x
      obtain rfl : b = true := Option.some.inj x
      induction p using List.reverseRecOn with
      | nil => exact Or.inl (boundary_zero F)
      | append_singleton p s _ =>
        obtain ⟨a,m⟩ := s
        cases a with
        | false => exact Or.inr (last_run _ _ _)
        | true =>
          left
          apply (t.aligned _ (List.prefix_append _ _) true).mp
          rw [bits_append]
          apply h (bits p) true (bits q)
          rw [List.append_assoc, bits_append]
          rfl
  · exact fun a => a.elim (root_cut t e (Or.inr x)) (fun y => contact t e y x)

theorem retained_Y {F G : Forest} (t : Track d S (physical F G))
    (h : Marked S (bits d)) (j : Join F G (expand d)) (e : expand d = u ++ v)
    (y : u.getLast? = some false) :
    Between d u v ↔ Boundary G (u.count false) ∨ v.head? = some true := by
  constructor
  · rintro ⟨p,q,rfl,rfl,rfl⟩
    induction p using List.reverseRecOn with
    | nil => cases y
    | append_singleton p s _ =>
      obtain ⟨a,n⟩ := s
      rw [last_run] at y
      obtain rfl : a = false := Option.some.inj y
      cases q with
      | nil =>
        simp only [List.append_nil] at j
        exact Or.inl (by rw [j.2]; exact boundary_end _)
      | cons r q =>
        obtain ⟨b,m⟩ := r
        cases b with
        | true => exact Or.inr (by rw [expand_cons]; rfl)
        | false =>
          left
          apply (t.aligned _ (List.prefix_append _ _) false).mp
          rw [bits_append]
          apply h (bits p) false (bits q)
          rw [List.append_assoc, bits_append]
          rfl
  · exact fun a => a.elim (root_cut t e (Or.inl y)) (contact t e y)

theorem Board.no_source {a : Board D} (g : a.atomic) (x : a.x = []) :
    ∃ F, a = Board.blank F := by
  have j := g.1
  rw [Board.joined, x, right_join] at j
  cases e : a.y with
  | nil =>
    rw [e] at j
    exact (g.2.1 j).elim
  | cons F l =>
    let b : Board D := ⟨[],l,List.replicate (size (glue l)) false⟩
    have h : (Board.blank F).cat b = a.cat (Board.empty D) := by
      apply Board.ext
      · simp [Board.cat, Board.empty, Board.blank, b, x]
      · simp [Board.cat, Board.empty, Board.blank, b, e]
      · rw [e] at j
        change a.s = List.replicate (size (F.val ++ glue l)) false at j
        rw [size_append, List.replicate_add] at j
        exact j.symm.trans (List.append_nil _).symm
    have pre : (Board.blank F).s <+: a.s :=
      ⟨b.s, (congrArg Board.s h).trans (List.append_nil _)⟩
    exact ⟨F,(Board.first (Board.blank_atomic _) g h pre).symm⟩

end Growth1324.Lower.BlockRenewal

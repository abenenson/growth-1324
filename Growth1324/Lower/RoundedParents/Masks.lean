module

public import Growth1324.Lower.RoundedParents.Realize

@[expose] public section

/-! A second mask is addressed in the order of the retained letters. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace
open Growth1324.Forest.Cuts (rank)

variable {b c : Bits} {l n i : Nat}

theorem occ_bounds (h : Occ b true l n) : l < b.count true ∧ n < b.length := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  simp [List.count_append]

theorem occ_reverse (h : Occ b true l n) :
    Occ b.reverse true (b.count true - (l+1)) (b.length - (n+1)) := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  refine ⟨v.reverse, u.reverse, by simp, ?_, ?_⟩
  · simp [List.count_append]
    omega
  · simp
    omega

/-- A false bit consumes no second-stage input. The empty fallback for missing
input is irrelevant under the count constraint. -/
def liftMask : Bits → Bits → Bits
  | [], _ => []
  | false :: u, v => false :: liftMask u v
  | true :: u, [] => false :: liftMask u []
  | true :: u, x :: v => x :: liftMask u v

theorem lift_length (b c : Bits) : (liftMask b c).length = b.length := by
  induction b generalizing c with
  | nil => rfl
  | cons x b ih => cases x <;> cases c <;> simp [liftMask, ih]

theorem lift_count (hc : c.length = b.count true) :
    (liftMask b c).count true = c.count true := by
  induction b generalizing c with
  | nil => simp at hc; subst c; rfl
  | cons x b ih =>
    cases x with
    | false => simp [liftMask, ih (by simpa using hc : c.length = b.count true)]
    | true =>
      cases c with
      | nil => simp at hc
      | cons x c =>
        simp at hc
        simp [liftMask, List.count_cons, ih hc]

theorem lift_rank (hc : c.length = b.count true) (i : Nat) :
    rank (liftMask b c) true i = rank c true (rank b true i) := by
  induction b generalizing c i with
  | nil => simp [rank, liftMask]
  | cons x b ih =>
    cases i with
    | zero => simp [rank]
    | succ i =>
      cases x with
      | false =>
        simp at hc
        simpa [rank, liftMask] using ih hc i
      | true =>
        cases c with
        | nil => simp at hc
        | cons x c =>
          simp at hc
          have e := ih hc i
          unfold rank at e
          cases x <;> simp [rank, liftMask, e]

theorem lift_false (hc : c.length = b.count true) (h : b[n]? = some false) :
    (liftMask b c)[n]? = some false := by
  induction b generalizing c n with
  | nil => simp at h
  | cons x b ih =>
    cases x <;> cases c <;> cases n <;> simp [liftMask] at hc h ⊢ <;>
      exact ih hc h

theorem lift_at (hc : c.length = b.count true) (h : Occ b true l n) :
    (liftMask b c)[n]? = c[l]? := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  induction u generalizing c with
  | nil => cases c <;> simp [liftMask] at hc ⊢
  | cons x u ih =>
    cases x with
    | false =>
      simp at hc
      simpa [liftMask] using ih (c := c) (by simpa using hc)
    | true =>
      cases c with
      | nil => simp at hc
      | cons x c =>
        simp at hc
        simpa [liftMask] using ih (c := c) (by simpa using hc)

theorem lift_occ (hc : c.length = b.count true) (hb : Occ b true l n)
    (h : Occ c true i l) : Occ (liftMask b c) true i n := by
  apply occ_iff.mpr
  refine ⟨(lift_at hc hb).trans (occ_iff.mp h).1, ?_⟩
  change rank (liftMask b c) true n = i
  rw [lift_rank hc, show rank b true n = l from (occ_iff.mp hb).2]
  exact (occ_iff.mp h).2

theorem lift_append (hc : c.length = b.count true) (d e : Bits) :
    liftMask (b ++ d) (c ++ e) = liftMask b c ++ liftMask d e := by
  induction b generalizing c with
  | nil => simp at hc; subst c; rfl
  | cons x b ih =>
    cases x with
    | false => simp at hc; simp [liftMask, ih hc]
    | true =>
      cases c with
      | nil => simp at hc
      | cons x c => simp at hc; simp [liftMask, ih hc]

/-- Reversing the ambient order also reverses the order on surviving offsets. -/
theorem lift_reverse (hc : c.length = b.count true) :
    liftMask b.reverse c.reverse = (liftMask b c).reverse := by
  induction b generalizing c with
  | nil => rfl
  | cons x b ih =>
    cases x with
    | false =>
      simp at hc
      have h := lift_append (by simpa using hc : c.reverse.length = b.reverse.count true)
        [false] []
      simpa [liftMask, ih hc] using h
    | true =>
      cases c with
      | nil => simp at hc
      | cons x c =>
        simp at hc
        have h := lift_append (by simpa using hc : c.reverse.length = b.reverse.count true)
          [true] [x]
        simpa [liftMask, ih hc] using h

end Growth1324.Lower.RoundedParents

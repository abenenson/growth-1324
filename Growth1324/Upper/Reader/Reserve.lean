import Growth1324.Upper.Reader.Contour

open Function
namespace Floor

abbrev R := Fin 8

def cap (n : ℕ) : R := ⟨min n 7, by omega⟩
def inc (r : R) := cap (r.val + 1)
def join (r x : R) := cap (r.val + x.val)

/-- None kills the token. The test is on the reserve *after* the opens. -/
def dec (r : R) : Option R :=
  if r.val = 0 then none else if r.val = 7 then some 7 else some (cap (r.val - 1))

def token (r : R) (t : ℕ) := dec (inc^[t] r)

theorem count (t : ℕ) (r : R) : inc^[t] r = cap (r.val + t) := by
  induction t with
  | zero =>
    apply Fin.ext
    change r.val = min (r.val+0) 7
    omega
  | succ t ih =>
    rw [iterate_succ_apply', ih]
    apply Fin.ext
    unfold inc cap
    simp only
    omega

theorem saturated (r : R) (t : ℕ) (h : 7 ≤ r.val + t) :
    inc^[t] r = 7 ∧ token r t = some 7 := by
  have e : inc^[t] r = 7 := by
    rw [count]
    apply Fin.ext
    exact min_eq_right h
  rw [token, e]
  exact ⟨rfl,rfl⟩

theorem forbidden (r : R) (t : ℕ) : token r t = none ↔ r.val + t = 0 := by
  have d (x : R) : dec x = none ↔ x.val = 0 := by
    unfold dec
    split_ifs <;> simp_all
  rw [token, d, count]
  change min (r.val + t) 7 = 0 ↔ _
  omega

theorem unsaturated (r : R) (t : ℕ) (lo : 0 < r.val + t) (hi : r.val + t < 7) :
    token r t = some (cap (r.val + t - 1)) := by
  rw [token, count]
  simp only [dec, cap, min_eq_left hi.le, ite_eq_right lo.ne', ite_eq_right hi.ne]

theorem associate (a b c : R) : join (join a b) c = join a (join b c) := by
  apply Fin.ext
  simp only [join, cap]
  omega

theorem absorbs (r : R) : join 7 r = 7 ∧ join r 7 = 7 := by
  constructor <;> apply Fin.ext <;> simp [join, cap]

/-- Only an unsaturated reserve certifies an exact count. -/
def Tracks (n : ℕ) (r : R) : Prop := r.val = 7 ∨ r.val = n

theorem add {n m : ℕ} {r x : R} (a : Tracks n r) (b : Tracks m x) :
    Tracks (n + m) (join r x) := by
  unfold Tracks at *
  simp only [join, cap]
  omega

theorem simulateToken {n t : ℕ} {r : R} (a : Tracks n r) (h : 0 < n+t) :
    ∃ x, token r t = some x ∧ Tracks (n+t-1) x := by
  by_cases top : 7 ≤ r.val + t
  · exact ⟨7, (saturated r t top).2, Or.inl rfl⟩
  unfold Tracks at a
  refine ⟨_, unsaturated r t (by omega) (by omega), Or.inr ?_⟩
  simp only [cap]
  omega

inductive Event
  | emit (t : ℕ)
  | stop
  | back

/-- One count per active floor. A stop saves this level and starts children.
A return cannot access any level older than its caller. -/
inductive TrueRun : List ℕ → List Event → List ℕ → Prop
  | nil {s} : TrueRun s [] s
  | emit {s n t es z} : 0 < n+t → TrueRun ((n+t-1)::s) es z →
      TrueRun (n::s) (.emit t :: es) z
  | stop {s n es z} : TrueRun (0::n::s) es z → TrueRun (n::s) (.stop::es) z
  | back {s n m es z} : TrueRun ((n+m)::s) es z → TrueRun (m::n::s) (.back::es) z

inductive Allowed : List R → List Event → List R → Prop
  | nil {s} : Allowed s [] s
  | emit {s r x t es z} : token r t = some x → Allowed (x::s) es z →
      Allowed (r::s) (.emit t :: es) z
  | stop {s r es z} : Allowed (0::r::s) es z → Allowed (r::s) (.stop::es) z
  | back {s r x es z} : Allowed (join r x::s) es z → Allowed (x::r::s) (.back::es) z

theorem simulate {ns es ns'} (run : TrueRun ns es ns') {rs}
    (h : List.Forall₂ Tracks ns rs) :
    ∃ rs', Allowed rs es rs' ∧ List.Forall₂ Tracks ns' rs' := by
  induction run generalizing rs with
  | nil => exact ⟨_, .nil, h⟩
  | emit pos _ ih =>
    cases h with
    | cons a b =>
      obtain ⟨x,hx,tx⟩ := simulateToken a pos
      obtain ⟨z,hz,tz⟩ := ih (.cons tx b)
      exact ⟨z,.emit hx hz,tz⟩
  | stop _ ih =>
    cases h with
    | cons a b =>
      obtain ⟨z,hz,tz⟩ := ih (.cons (show Tracks 0 0 from Or.inr rfl) (.cons a b))
      exact ⟨z,.stop hz,tz⟩
  | back _ ih =>
    cases h with
    | cons x b =>
      cases b with
      | cons r s =>
        obtain ⟨z,hz,tz⟩ := ih (.cons (add r x) s)
        exact ⟨z,.back hz,tz⟩

/-- The root may be made free. The final exact stack is unrestricted. -/
theorem relax {n es ns'} (run : TrueRun [n] es ns') :
    ∃ z, Allowed [7] es z := by
  obtain ⟨z,hz,_⟩ := simulate run (rs := [7]) (.cons (Or.inl rfl) .nil)
  exact ⟨z,hz⟩

end Floor

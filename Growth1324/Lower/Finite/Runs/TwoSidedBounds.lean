module

public import Growth1324.Lower.Finite.Jumps.OrdinaryIntervals
public import Growth1324.Lower.Finite.Jumps.ProfileDomination

/-! # Two-sided bounds on ordinary runs from one finite table

The ordinary path sum of a profile satisfies a closed recurrence in itself: at every gap,
pay one constant for the run of the available interval times the run of the rest. The
constant is the small root in its own units, minus one. A complete profile occurs once on
its own right side, and that term is moved to the left before dividing.

A finite table is accepted when every stored row passes one integer comparison at each end.
No comparison mentions a run, so neither end is assumed.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {g : ℕ} {r : ℝ} {p : Code}

/-! ## The recurrence -/

/-- The weight of one pair of intervals. -/
def turn (r : ℝ) := r/unit-1

theorem run_nil (z d : ℝ) : run z d [] = 1 := by simp [run,Cuts.paths]

theorem origin (hr : SmallRoot g r) : joint (rate g) [] [] = r/unit := by
  rw [joint,(joint_sum hr whole_nil.1 whole_nil).tsum_eq,(Values.solves g r).init]

theorem turn_eq (hr : SmallRoot g r) :
    (rate g)⁻¹/den g r = r/unit ∧ (rate g)⁻¹/den g r/den g r = turn r := by
  obtain ⟨_,hd⟩ := positive hr
  have a := axis_run hr whole_nil.1
  rw [run_nil,mul_one,origin hr] at a
  refine ⟨a.symm,?_⟩
  have e := den_eq hr
  rw [origin hr] at e
  have m := (div_eq_iff hd.ne').mp a.symm
  rw [← a,turn,div_eq_iff hd.ne',sub_mul,one_mul,← m]
  linarith only [e]

theorem run_rec (hr : SmallRoot g r) (hp : Normal p) :
    run (rate g) (den g r) p = 1 + turn r * ∑ j ∈ range p.length,
      run (rate g) (den g r) (available p (j+1)) * run (rate g) (den g r) (suffix p (j+1)) := by
  obtain ⟨hz,hd⟩ := positive hr
  have hA : 0 < (rate g)⁻¹/den g r := div_pos (inv_pos.mpr hz) hd
  have e := axis_strict hr hp
  rw [axis_run hr hp] at e
  apply mul_left_cancel₀ hA.ne'
  rw [e,mul_add,mul_one,← (turn_eq hr).2,mul_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [axis_run hr (show Normal (available p (j+1)) from normal_part ..),
    axis_run hr (show Normal (suffix p (j+1)) from normal_part ..)]
  ring

theorem suffix_last : suffix p p.length = [] :=
  List.length_eq_zero_iff.mp (by simp [suffix,length_part])

theorem suffix_lt {j : ℕ} (hj : j < p.length) : (suffix p (j+1)).length < p.length := by
  rw [suffix,length_part]
  omega

theorem available_le {j : ℕ} : (available p j).length ≤ j := by
  rw [available,length_part]
  omega

/-- The only interval that is not shorter is the whole of a complete profile. -/
theorem available_self (hp : Normal p) :
    (available p p.length).length < p.length ∨ available p p.length = p := by
  by_cases h : p.length ≤ width p p.length
  · right
    rw [available,Nat.sub_eq_zero_of_le h]
    exact hp.full
  left
  rw [available,length_part]
  omega

/-! ## One row -/

/-- Table entries are integers over 10^16, the scale of the site tables. -/
def grain : ℕ := 10^16

def gather (v : Code → Option Box) (p : Code) : Option Box :=
  foldBox p.length fun j ↦ do
    return (← v (available p (j+1))).mul (← v (suffix p (j+1)))

/-- Two integer comparisons. A missing interval fails the row. -/
def rowOK (h : Params) (v : Code → Option Box) (p : Code) (e : Box) : Bool :=
  match gather v p with
  | none => false
  | some s =>
    decide (e.lo*(grain*unit) ≤ grain*grain*unit+(h.root.lo-unit)*s.lo) &&
      decide (grain*grain*unit+(h.root.hi-unit)*s.hi ≤ e.hi*(grain*unit))

private theorem fold_succ {m : ℕ} {f : ℕ → Option Box} {u : Box}
    (h : foldBox (m+1) f = some u) :
    ∃ s t, foldBox m f = some s ∧ f m = some t ∧ u = s.add t := by
  unfold foldBox at h ⊢
  rw [List.range_succ,List.foldlM_append] at h
  simp only [bind,pure,Option.bind_eq_some_iff,List.foldlM_cons,List.foldlM_nil,
    Option.some.injEq] at h
  obtain ⟨s,hs,x,⟨t,ht,rfl⟩,rfl⟩ := h
  exact ⟨s,t,hs,ht,rfl⟩

private theorem fold_holds {m : ℕ} {f : ℕ → Option Box} {F : ℕ → ℝ}
    (hf : ∀ j < m, ∀ t, f j = some t → t.Holds (F j)) {s : Box} (h : foldBox m f = some s) :
    s.Holds (∑ j ∈ range m, F j) := by
  induction m generalizing s with
  | zero =>
    cases h
    simp [Box.Holds]
  | succ m ih =>
    obtain ⟨u,t,hu,ht,rfl⟩ := fold_succ h
    rw [sum_range_succ]
    exact (ih (fun j hj ↦ hf j (hj.trans m.lt_succ_self)) hu).add (hf m m.lt_succ_self t ht)

/-! ## Moving the self term -/

private theorem strict_turn {u k X R : ℝ} (hu : 0 < u) (hk : 0 ≤ k) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (eq : u*R = u+k*(X+R)) : 0 < u-k := by
  by_contra bad
  have a := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp bad) hR
  have b := mul_nonneg hk hX
  linarith only [eq,a,b,hu]

private theorem above {G u k K X x R U S a b : ℝ} (hG : 0 < G) (hu : 0 < u) (hk : 0 ≤ k)
    (kK : k ≤ K) (hX : 0 ≤ X) (hR : 0 ≤ R) (ha : 0 ≤ a) (hS : G*G*X ≤ S) (hb : G ≤ b)
    (eq : u*R = u+k*(X+x)) (row : G*G*u+K*(S+a*b) ≤ U*(G*u))
    (alt : G*x ≤ a ∨ x = R ∧ a = U) : G*R ≤ U := by
  have low : G*G*X+a*G ≤ S+a*b := add_le_add hS (mul_le_mul_of_nonneg_left hb ha)
  have nn : 0 ≤ G*G*X+a*G := by positivity
  have t : k*(G*G*X+a*G) ≤ K*(S+a*b) := mul_le_mul kK low nn (hk.trans kK)
  rcases alt with h|⟨rfl,rfl⟩
  · refine le_of_mul_le_mul_right ?_ (mul_pos hG hu)
    have s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hG.le) hk
    have e : G*R*(G*u) = G*G*u+k*(G*G*X+G*x*G) := by linear_combination G*G*eq
    rw [e]
    linarith only [s,t,row]
  have pos := strict_turn hu hk hX hR eq
  refine le_of_mul_le_mul_right ?_ (mul_pos hG pos)
  have e : G*x*(G*(u-k)) = G*G*u+k*(G*G*X) := by linear_combination G*G*eq
  rw [e]
  linarith only [t,row]

private theorem below {G u k K X x R U S a b : ℝ} (hG : 0 < G) (hu : 0 < u) (hk : 0 ≤ k)
    (kK : K ≤ k) (hX : 0 ≤ X) (hR : 0 ≤ R) (ha : 0 ≤ a) (hS : S ≤ G*G*X) (hS' : 0 ≤ S)
    (hb : b ≤ G) (hb' : 0 ≤ b) (eq : u*R = u+k*(X+x))
    (row : U*(G*u) ≤ G*G*u+K*(S+a*b)) (alt : a ≤ G*x ∨ x = R ∧ a = U) : U ≤ G*R := by
  have low : S+a*b ≤ G*G*X+a*G := add_le_add hS (mul_le_mul_of_nonneg_left hb ha)
  have t : K*(S+a*b) ≤ k*(G*G*X+a*G) := mul_le_mul kK low (by positivity) hk
  rcases alt with h|⟨rfl,rfl⟩
  · refine le_of_mul_le_mul_right ?_ (mul_pos hG hu)
    have s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hG.le) hk
    have e : G*R*(G*u) = G*G*u+k*(G*G*X+G*x*G) := by linear_combination G*G*eq
    rw [e]
    linarith only [s,t,row]
  have pos := strict_turn hu hk hX hR eq
  refine le_of_mul_le_mul_right ?_ (mul_pos hG pos)
  have e : G*x*(G*(u-k)) = G*G*u+k*(G*G*X) := by linear_combination G*G*eq
  rw [e]
  linarith only [t,row]

/-! ## Every stored row is sound -/

section Sound
variable {h : Params} {v : Code → Option Box}

private theorem root_low (hr : SmallRoot g r) : (unit:ℝ) ≤ r := by
  have e := hr.eqn
  have n : 0 ≤ r*r/g := div_nonneg (mul_self_nonneg r) (Nat.cast_nonneg g)
  linarith only [e,n]

private theorem weights (hr : SmallRoot h.g r) (valid : h.Valid r) :
    ((h.root.lo-unit:ℕ):ℝ) ≤ r-unit ∧ r-unit ≤ ((h.root.hi-unit:ℕ):ℝ) := by
  have u := root_low hr
  constructor
  · by_cases le : unit ≤ h.root.lo
    · rw [Nat.cast_sub le]
      exact sub_le_sub_right valid.holds.1 _
    rw [Nat.sub_eq_zero_of_le (not_le.mp le).le,Nat.cast_zero]
    exact sub_nonneg.mpr u
  rw [Nat.cast_sub (by exact_mod_cast u.trans valid.holds.2)]
  exact sub_le_sub_right valid.holds.2 _

/-- The induction uses the recurrence, the empty value and the sign of `R`, and nothing else. -/
private theorem holds {R : Code → ℝ} (nil : R [] = 1) (nn : ∀ q, 0 ≤ R q)
    (step : ∀ q, Normal q → R q = 1 + turn r * ∑ j ∈ range q.length,
      R (available q (j+1)) * R (suffix q (j+1)))
    (hr : SmallRoot h.g r) (valid : h.Valid r)
    (rows : ∀ q e, v q = some e → rowOK h v q e = true) {p : Code} {e : Box} (hp : Normal p)
    (he : v p = some e) : e.Holds (grain*R p) := by
  induction len : p.length using Nat.strong_induction_on generalizing p e with
  | ind n ih =>
    have hG : (0:ℝ) < grain := by norm_num [grain]
    have hu : (0:ℝ) < unit := unit_pos
    have hk : 0 ≤ r-unit := sub_nonneg.mpr (root_low hr)
    obtain ⟨wl,wh⟩ := weights hr valid
    have row := rows p e he
    unfold rowOK at row
    split at row
    · contradiction
    rename_i s hs
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨lo,hi⟩ := row
    have lo' : (e.lo:ℝ)*(grain*unit) ≤ grain*grain*unit+((h.root.lo-unit:ℕ):ℝ)*s.lo := by
      exact_mod_cast lo
    have hi' : (grain:ℝ)*grain*unit+((h.root.hi-unit:ℕ):ℝ)*s.hi ≤ e.hi*(grain*unit) := by
      exact_mod_cast hi
    rw [gather,len] at hs
    cases n with
    | zero =>
      cases hs
      obtain rfl := List.length_eq_zero_iff.mp len
      rw [nil,mul_one]
      simp only [Nat.cast_zero,mul_zero,add_zero,mul_assoc] at lo' hi'
      have pos := mul_pos hG hu
      exact ⟨le_of_mul_le_mul_right lo' pos,le_of_mul_le_mul_right hi' pos⟩
    | succ m =>
      obtain ⟨s,t,front,ht,rfl⟩ := fold_succ hs
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ht
      obtain ⟨a,ha,b,hb,rfl⟩ := ht
      have sums : s.Holds (∑ j ∈ range m,
          grain*R (available p (j+1))*(grain*R (suffix p (j+1)))) := by
        refine fold_holds (fun j hj t ht ↦ ?_) front
        simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ht
        obtain ⟨x,hx,y,hy,rfl⟩ := ht
        exact (ih _ (available_le.trans_lt (Nat.succ_lt_succ hj)) (normal_part ..) hx rfl).mul
          (ih _ ((suffix_lt (by omega)).trans_eq len) (normal_part ..) hy rfl)
      have pull : (∑ j ∈ range m, grain*R (available p (j+1))*(grain*R (suffix p (j+1)))) =
          grain*grain*∑ j ∈ range m, R (available p (j+1))*R (suffix p (j+1)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [pull] at sums
      have last : suffix p (m+1) = [] := len ▸ suffix_last
      rw [last] at hb
      have end' := ih 0 m.succ_pos whole_nil.1 hb rfl
      rw [nil,mul_one] at end'
      have eq : (unit:ℝ)*R p = unit+(r-unit)*((∑ j ∈ range m,
          R (available p (j+1))*R (suffix p (j+1)))+R (available p (m+1))) := by
        have q := step p hp
        have c : (unit:ℝ)*turn r = r-unit := by
          rw [turn]
          field_simp
        rw [len,sum_range_succ,last,nil,mul_one] at q
        rw [q,mul_add,mul_one,← mul_assoc,c]
      have nonneg : 0 ≤ ∑ j ∈ range m, R (available p (j+1))*R (suffix p (j+1)) :=
        sum_nonneg fun j _ ↦ mul_nonneg (nn _) (nn _)
      have alt : a.Holds (grain*R (available p (m+1))) ∨ R (available p (m+1)) = R p ∧ a = e := by
        rcases available_self hp with lt|same
        · rw [len] at lt
          exact .inl (ih _ lt (normal_part ..) ha rfl)
        rw [len] at same
        rw [same] at ha ⊢
        exact .inr ⟨rfl,Option.some.inj (ha.symm.trans he)⟩
      simp only [Box.add,Box.mul,Nat.cast_add,Nat.cast_mul] at lo' hi'
      exact ⟨below hG hu hk wl nonneg (nn _) (Nat.cast_nonneg _) sums.1 (Nat.cast_nonneg _)
          end'.1 (Nat.cast_nonneg _) eq lo' (alt.imp (·.1) fun q ↦ ⟨q.1,by rw [q.2]⟩),
        above hG hu hk wh nonneg (nn _) (Nat.cast_nonneg _) sums.2 end'.2 eq hi'
          (alt.imp (·.2) fun q ↦ ⟨q.1,by rw [q.2]⟩)⟩

/-- If all rows pass, each stored box for a normal profile encloses its run scaled by `grain`,
assuming a small root and a valid root enclosure. -/
theorem enclosed (hr : SmallRoot h.g r) (valid : h.Valid r)
    (rows : ∀ q e, v q = some e → rowOK h v q e = true) {p : Code} {e : Box} (hp : Normal p)
    (he : v p = some e) : e.Holds (grain*run (rate h.g) (den h.g r) p) :=
  holds (run_nil _ _) (fun _ ↦ Wider.paths_nn hr _ _) (fun _ hq ↦ run_rec hr hq) hr valid rows
    hp he

end Sound

/-! ## The root box -/

/-- A finite test for the root box at any grid, not only at multiples of 10^19. -/
def rootOK (h : Params) (k : ℕ) : Bool :=
  decide (h.root.lo ≤ iter h.g k) && decide (unit ≤ h.root.hi) &&
    decide (h.root.hi+h.root.hi < h.g) &&
    decide (h.root.hi*h.root.hi ≤ h.g*(h.root.hi-unit))

theorem root_valid {h : Params} {k : ℕ} (ok : rootOK h k = true) (hr : SmallRoot h.g r) :
    h.Valid r := by
  simp only [rootOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lo,one⟩,small⟩,test⟩ := ok
  exact ⟨⟨(Nat.cast_le.mpr lo).trans (hr.lower k),hr.upper one small test⟩,small⟩

/-! ## A stored table

The search key only chooses a branch. The whole profile is compared at the leaf, so nothing is
assumed about the order or the source of the entries. -/

def mark (p : Code) := p.foldl (fun a i ↦ a*32+i+1) 0

inductive Shelf
  | tip (p : Code) (e : Box)
  | fork (pivot : ℕ) (left right : Shelf)

namespace Shelf

def find (p : Code) (k : ℕ) : Shelf → Option Box
  | .tip q e => if q == p then some e else none
  | .fork j a b => if k < j then a.find p k else b.find p k

def read (T : Shelf) (p : Code) : Option Box := T.find p (mark p)

def all (f : Code → Box → Bool) : Shelf → Bool
  | .tip p e => f p e
  | .fork _ a b => a.all f && b.all f

/-- Each half can be checked in its own module, since the rows read the complete table. -/
def ok (T : Shelf) (h : Params) : Bool := T.all (rowOK h T.read)

theorem found {T : Shelf} {f : Code → Box → Bool} (ok : T.all f = true) {p : Code} {k : ℕ}
    {e : Box} (he : T.find p k = some e) : f p e = true := by
  induction T with
  | tip q x =>
    simp only [find,beq_iff_eq,Option.ite_none_right_eq_some,Option.some.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ok
  | fork j a b ha hb =>
    rw [all,Bool.and_eq_true] at ok
    rw [find] at he
    split at he
    · exact ha ok.1 he
    exact hb ok.2 he

theorem sound {T : Shelf} {h : Params} (hr : SmallRoot h.g r) (valid : h.Valid r)
    (ok : T.ok h = true) {p : Code} {e : Box} (hp : Normal p) (he : T.read p = some e) :
    e.Holds (grain*run (rate h.g) (den h.g r) p) :=
  enclosed hr valid (fun _ _ x ↦ found ok x) hp he

end Shelf
end
end Domino.Checker.Direct.Cuts.Jump

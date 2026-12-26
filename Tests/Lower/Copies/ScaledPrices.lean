module

public import Growth1324.Lower.Finite.Copies.Scaled.ProvedStep

/-! # Controls for scaled copies

The accepted cases show the factor of a path, a copy with itself, two copies of
one source, a mixed pair and the empty partner. The refused cases drop one
condition each. Several use prices that meet every original test with equality,
so that any excess is seen at once.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Copy.Controls
open Forest Finset Real Jump Jump.Prices
noncomputable section

variable {g : ℕ} {r : ℝ} {ι : Type} {c p : Code}

/-! ### Deletions and factors that are accepted -/

example : erase 1 [0,2] = [1] := by decide
example : erase 1 [0,0,1,4] = [0,1,3] := by decide
example : erase 1 [0,0,3] = [0,2] ∧ erase 2 [0,0,3] = [0,2] := by decide

/-- The barrier of the third gap moves up to the next gap kept. -/
example : erase 2 [1,0,1,4] = [1,0,3] := by decide

example : Kept (fun j ↦ ([0,2] : List ℕ).getD j 0) [1] [0,2] := by decide
example : Kept (fun j ↦ ([0,1,3] : List ℕ).getD j 0) [0,2] [0,1,3] := by decide

/-- The next gap reaches the deleted one, so the step is full. -/
theorem chain_full : product r [0,2] [1] = high r := by
  rw [product,product,one_mul,gain_high (by decide)]

theorem flat_full : product r [1,2] [1] = high r := by
  rw [product,product,one_mul,gain_high (by decide)]

/-- The next gap has width zero, so the step earns `C` only. -/
theorem isolated_low : product r [0,0,1,4] [1] = low r := by
  rw [product,product,one_mul,gain_low (by decide)]

/-- Two lists with the same final code and different factors. Each factor is
read from the code at hand. -/
theorem order_good : product r [0,0,3] [2,1] = high r * high r := by
  rw [product,show erase 2 [0,0,3] = [0,2] by decide,chain_full,gain_high (by decide)]

theorem order_poor : product r [0,0,3] [1,1] = high r * low r := by
  rw [product,show erase 1 [0,0,3] = [0,2] by decide,chain_full,gain_low (by decide)]

/-- The power of the full step is not the factor of every path. -/
theorem power_refused (hr : SmallRoot g r) : product r [0,0,3] [1,1] < high r ^ 2 := by
  rw [order_poor,sq]
  exact mul_lt_mul_of_pos_left (low_lt_high hr)
    (zero_lt_one.trans ((one_lt_low hr).trans (low_lt_high hr)))

theorem lift_of_eq {ks : List ℕ} (h : erases p ks = c) : Lift c (erases p ks) :=
  h ▸ Lift.refl c

theorem chain_route : Route r [1] [0,2] (high r) := by
  rw [← chain_full]
  exact route r [1] ⟨rfl,rfl⟩ (by decide) (lift_of_eq (by decide))

theorem flat_route : Route r [1] [1,2] (high r) := by
  rw [← flat_full]
  exact route r [1] ⟨rfl,rfl⟩ (by decide) (lift_of_eq (by decide))

theorem isolated_route : Route r [0,1,3] [0,0,1,4] (low r) := by
  rw [← isolated_low]
  exact route r [1] ⟨rfl,rfl⟩ (by decide) (lift_of_eq (by decide))

section Accepted
variable (hr : SmallRoot g r)
include hr

/-- A copy with itself pays the square, out of the diagonal of its source. -/
theorem self_pair : high r * high r * paired (rate g) (den g r) [1] [1] ≤
    paired (rate g) (den g r) [0,2] [0,2] :=
  chain_route.pair_le hr chain_route ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

/-- Two different copies of one source use the same diagonal. -/
theorem twin_pair : high r * high r * paired (rate g) (den g r) [1] [1] ≤
    paired (rate g) (den g r) [0,2] [1,2] :=
  chain_route.pair_le hr flat_route ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

/-- Different sources, with different factors, in both orders. -/
theorem mixed_pair :
    low r * high r * paired (rate g) (den g r) [0,1,3] [1] ≤
        paired (rate g) (den g r) [0,0,1,4] [0,2] ∧
      high r * low r * paired (rate g) (den g r) [1] [0,1,3] ≤
        paired (rate g) (den g r) [0,2] [0,0,1,4] :=
  ⟨isolated_route.pair_le hr chain_route ⟨rfl,rfl⟩ ⟨rfl,rfl⟩,
    chain_route.pair_le hr isolated_route ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩

/-- The partner may be empty, or a code that was itself lifted. -/
theorem partners :
    high r * paired (rate g) (den g r) [1] [] ≤ paired (rate g) (den g r) [0,2] [] ∧
      high r * paired (rate g) (den g r) [1] [0,2] ≤ paired (rate g) (den g r) [0,2] [0,2] :=
  ⟨chain_route.source_le hr ⟨rfl,rfl⟩ whole_nil,
    chain_route.source_le hr ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩

end Accepted

/-! ### Gap zero -/

/-- A chain of two vertices. -/
def two : Forest := .node (.node .nil .nil) .nil

theorem zero_refused : ¬ Deletes 0 c p := fun h ↦ absurd h.first (Nat.lt_irrefl 0)

example : inner [0,1,2,4] [0] = false ∧ inner [0,1,2,4] [4] = false := by decide

/-- Without its first gap `[0,1,2,4]` is `[1,2,3]`, which has more placements
through gap zero. -/
theorem front_count : hit [1,2,3] two = 4 ∧ hit [0,1,2,4] two = 2 := by decide +kernel

theorem front_refused : ¬ Lift [1,2,3] [0,1,2,4] := by
  rintro ⟨f,h0,h⟩
  have le := h.hit_le h0 (by decide) two
  rw [front_count.1,front_count.2] at le
  omega

theorem front_no_route {f : ℝ} : ¬ Route r [1,2,3] [0,1,2,4] f := fun h ↦ front_refused h.lift

/-- The empty code on a nonempty one: the interaction step is false there. -/
example : hit [] .nil = 1 ∧ hit [1] .nil = 0 := by decide

/-! ### Width -/

theorem wide_count : hit [1,2] two = 3 ∧ hit [0,2] two = 2 := by decide +kernel

/-- Equal length does not help a code that is wider than the interval. -/
theorem wide_refused : ¬ Lift [1,2] [0,2] := by
  rintro ⟨f,h0,h⟩
  have le := h.hit_le h0 (by decide) two
  rw [wide_count.1,wide_count.2] at le
  omega

/-- Clipping the widths without moving the barrier leaves too wide a code. -/
theorem clipped_refused : ¬ Deletes 2 [1,1,3] [1,0,1,4] := fun h ↦
  absurd (h.embeds.barrier 2 (by decide)) (by decide)

/-- At width zero the full step is not granted. -/
theorem upgrade_refused (hr : SmallRoot g r) :
    gain r 1 [0,0,1,4] = low r ∧ gain r 1 [0,0,1,4] < high r := by
  have h : gain r 1 [0,0,1,4] = low r := gain_low (by decide)
  exact ⟨h,h ▸ low_lt_high hr⟩

/-! ### Prices that meet every test with equality -/

theorem retained_empty_pos (hr : SmallRoot g r) : 0 < retained (rate g) [] [] := by
  have hz : 0 ≤ rate g := by unfold rate; positivity
  unfold retained
  refine (retained_sum hr whole_nil whole_nil).summable.tsum_pos
    (fun f ↦ mul_nonneg (mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) .nil ?_
  rw [tie,tie]
  simp [nodes]

theorem paired_pos (hr : SmallRoot g r) (p q : Code) : 0 < paired (rate g) (den g r) p q := by
  have hd : 0 < den g r := div_pos (den_pos hr) unit_pos
  have base : 0 < paired (rate g) (den g r) [] [] := by
    have e : paired (rate g) (den g r) [] [] = interaction (rate g) (den g r) [] [] := by
      simp [paired,act,width,paths]
    rw [e,interaction]
    have h := div_pos (retained_empty_pos hr) hd
    exact add_pos h (mul_pos h h)
  refine base.trans_le ((empty_right hr [] p).trans ?_)
  rw [paired_flip hr [] p]
  exact empty_right hr p q

/-- Budgets one, and scores that make every test an equality. -/
def tight (g : ℕ) (r : ℝ) (code : ι → Code) (whole : ∀ i, Whole (code i)) : Prices ι where
  code := code
  budget _ := 1
  score i j := log (paired (rate g) (den g r) (code i) (code j))
  complete := whole
  nn _ := zero_le_one

theorem tight_test (hr : SmallRoot g r) (code : ι → Code) (whole : ∀ i, Whole (code i)) (i j : ι) :
    (tight g r code whole).budget i * (tight g r code whole).budget j *
      exp ((tight g r code whole).score i j) =
        paired (rate g) (den g r) (code i) (code j) := by
  change 1*1*exp (log _) = _
  rw [one_mul,one_mul,exp_log (paired_pos hr _ _)]

theorem tight_checked (hr : SmallRoot g r) (code : ι → Code) (whole : ∀ i, Whole (code i)) :
    (tight g r code whole).Checked (rate g) (den g r) :=
  fun i j ↦ (tight_test hr code whole i j).le

/-- One code and the empty one. -/
def pairOf (c : Code) (i : Bool) : Code := if i then c else []

theorem pairOf_whole (hc : Whole c) (i : Bool) : Whole (pairOf c i) := by
  cases i
  · exact whole_nil
  · exact hc

/-! ### Rounding the wrong way -/

/-- With nothing deleted the factor is one, and any larger number fails. -/
theorem raised_refused (hr : SmallRoot g r) (hc : Whole c) {x : ℝ} (hx : 1 < x) :
    ∃ b : Prices Bool, b.Checked (rate g) (den g r) ∧
      ¬ (x*b.budget true) * b.budget false * exp (b.score true false) ≤
        paired (rate g) (den g r) (b.code true) (b.code false) := by
  refine ⟨tight g r (pairOf c) (pairOf_whole hc),tight_checked hr _ _,?_⟩
  have e := tight_test hr (pairOf c) (pairOf_whole hc) true false
  rw [mul_assoc x,mul_assoc x,e,not_le]
  exact lt_mul_of_one_lt_left (paired_pos hr _ _) hx

/-- The same for the seed. It stays as it is. -/
theorem raised_seed_refused (hr : SmallRoot g r) {x : ℝ} (hx : 1 < x) :
    ∃ b : Prices Bool, b.Checked (rate g) (den g r) ∧ b.code false = [] ∧
      ¬ (x*b.budget false) * (x*b.budget false) * exp (b.score false false) ≤
        paired (rate g) (den g r) (b.code false) (b.code false) := by
  refine ⟨tight g r (pairOf [1]) (pairOf_whole ⟨rfl,rfl⟩),tight_checked hr _ _,rfl,?_⟩
  have e := tight_test hr (pairOf [1]) (pairOf_whole ⟨rfl,rfl⟩) false false
  rw [mul_mul_mul_comm x,mul_assoc (x*x),e,not_le]
  exact lt_mul_of_one_lt_left (paired_pos hr _ _) (one_lt_mul_of_lt_of_le hx hx.le)

/-- A root with exact values `C = 3/2` and full step `2`. -/
theorem toy : SmallRoot 4500000000000000000000000 1500000000000000000000000 := by
  constructor <;> norm_num [unit]

theorem toy_low : low 1500000000000000000000000 = 3/2 := by norm_num [low,unit]

theorem toy_high : high 1500000000000000000000000 = 2 := by rw [high,toy_low]; norm_num

/-- The integer tests accept the exact values on scale ten. -/
theorem toy_floors : Floors 1500000000000000000000000 10 15 20 :=
  Floors.of_check toy (by norm_num) (by norm_num [unit]) (by norm_num [unit]) (by norm_num)
    (by norm_num)

/-- A full set of copies at that root. The code `[1]` is copied to `[0,2]` with
budget two, the seed keeps budget one, and every ordered test holds. -/
theorem toy_copies : ∃ K : Copies 1500000000000000000000000
      (tight 4500000000000000000000000 1500000000000000000000000 (pairOf [1])
        (pairOf_whole ⟨rfl,rfl⟩)) Bool,
    K.shape true = [0,2] ∧ K.shape false = [] ∧ K.budget true = 2 ∧ K.budget false = 1 ∧
      K.prices.Checked (rate 4500000000000000000000000)
        (den 4500000000000000000000000 1500000000000000000000000) := by
  let K := ofLists toy toy_floors (tight 4500000000000000000000000 1500000000000000000000000
      (pairOf [1]) (pairOf_whole ⟨rfl,rfl⟩)) id (pairOf [0,2]) (fun i ↦ if i then [1] else [])
    (pairOf_whole ⟨rfl,rfl⟩) (by decide) (fun i ↦ by
      cases i
      · exact Lift.refl []
      · exact lift_of_eq (by decide))
  refine ⟨K,rfl,rfl,?_,?_,K.prices_checked toy (tight_checked toy _ _)⟩
  · change factor 10 15 20 [0,2] [1] * 1 = 2
    have e : floors 10 15 20 10 [0,2] [1] = 20 := by decide
    rw [factor,e]
    norm_num
  · change factor 10 15 20 [] [] * 1 = 1
    rw [factor_nil _ _ (by norm_num),one_mul]

/-- One unit more in either integer is refused. -/
theorem toy_up_refused : ¬ Floors 1500000000000000000000000 10 16 20 ∧
    ¬ Floors 1500000000000000000000000 10 15 21 := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · have := h.low_le
    rw [toy_low] at this
    norm_num at this
  · have := h.high_le
    rw [toy_high] at this
    norm_num at this

/-! ### Rounding at each site -/

theorem site_values : scaled 10 15 20 3 [0,0,3] [1] = 4 ∧ scaled 10 15 20 5 [0,0,3] [1] = 7 ∧
    scaled 10 15 20 6 [0,0,3] [1] = 9 ∧ scaled 10 15 20 7 [0,0,3] [1] = 10 := by decide

/-- One source, one copy, two sites with source amounts 3 and 5. The copy pays 4
and 7, and no discount of the source returns both. -/
theorem source_discount_refused : ¬ ∃ (f s : ℝ) (w : Bool → ℝ),
    s*w false = 3/10 ∧ s*w true = 5/10 ∧
      f*s*w false = (scaled 10 15 20 3 [0,0,3] [1] : ℝ)/10 ∧
      f*s*w true = (scaled 10 15 20 5 [0,0,3] [1] : ℝ)/10 := by
  rintro ⟨f,s,w,a,b,c,d⟩
  rw [mul_assoc,a,site_values.1] at c
  rw [mul_assoc,b,site_values.2.1] at d
  push_cast at c d
  linarith

/-- A copy budget that was itself rounded can lie below its site amounts. The
source has budget 7 and pays 6. The exact product covers the amount. -/
theorem rounded_budget_refused :
    ¬ (scaled 10 15 20 6 [0,0,3] [1] : ℝ)/10 ≤
        (scaled 10 15 20 7 [0,0,3] [1] : ℝ)/10 * (6/7) ∧
      (scaled 10 15 20 6 [0,0,3] [1] : ℝ)/10 ≤ 3/2*(7/10) * (6/7) := by
  rw [site_values.2.2.1,site_values.2.2.2]
  norm_num

/-- At budget zero nothing can be paid, and the discount is zero. -/
theorem zero_budget {B : Prices ι} {trial : ι → ℝ} (P : SitePay B trial) {i : ι}
    (zero : B.budget i = 0) : P.amount i = 0 ∧ P.discount i = 0 :=
  ⟨P.amount_zero zero,ite_eq_left zero⟩

/-! ### The diagonal test -/

/-- All tests between different sources hold with equality, and only the
diagonal of `[1]` is missing. Two copies of it at different codes then fail. -/
theorem missing_diagonal (hr : SmallRoot g r) :
    ∃ (b : Prices Bool) (K : Copies r b Bool),
      (∀ i j, ¬ (i = true ∧ j = true) →
        b.budget i * b.budget j * exp (b.score i j) ≤
          paired (rate g) (den g r) (b.code i) (b.code j)) ∧
      K.src true = K.src false ∧ K.shape true ≠ K.shape false ∧
      ¬ K.budget true * K.budget false * exp (b.score (K.src true) (K.src false)) ≤
        paired (rate g) (den g r) (K.shape true) (K.shape false) := by
  let P := paired (rate g) (den g r) [0,2] [1,2]
  let b : Prices Bool :=
    { tight g r (pairOf [1]) (pairOf_whole ⟨rfl,rfl⟩) with
      score := fun i j ↦ if i = true ∧ j = true then log P + 1 else
        log (paired (rate g) (den g r) (pairOf [1] i) (pairOf [1] j)) }
  have full := (one_lt_low hr).trans (low_lt_high hr)
  let K : Copies r b Bool :=
    { src := fun _ ↦ true
      shape := fun t ↦ if t then [0,2] else [1,2]
      budget := fun _ ↦ 1
      factor := fun _ ↦ high r
      whole := fun t ↦ by cases t <;> exact ⟨rfl,rfl⟩
      nn := fun _ ↦ zero_le_one
      route := fun t ↦ by
        cases t
        · exact flat_route
        · exact chain_route
      down := fun _ ↦ full.le.trans_eq (mul_one _).symm }
  have apart : ([0,2] : Code) ≠ [1,2] := by decide
  refine ⟨b,K,fun i j h ↦ ?_,rfl,apart,?_⟩
  · change 1*1*exp (if i = true ∧ j = true then log P + 1 else _) ≤ _
    rw [ite_eq_right h,one_mul,one_mul,exp_log (paired_pos hr _ _)]
    exact le_rfl
  · have both : true = true ∧ true = true := ⟨rfl,rfl⟩
    have top : b.score true true = log P + 1 :=
      ite_eq_left (e := log (paired (rate g) (den g r) [1] [1])) both
    have pos : 0 < P := paired_pos hr _ _
    change ¬ 1*1*exp (b.score true true) ≤ P
    rw [top,one_mul,one_mul,exp_add,exp_log pos,not_le]
    exact lt_mul_of_one_lt_right pos (one_lt_exp_iff.mpr one_pos)

/-! ### Residual rows -/

/-- An atom may use up its test. Any positive amount of the seed row beside it
is then too much, so a residual cannot be added to a copy. -/
theorem residual_refused (hr : SmallRoot g r) {x : ℝ} (hx : 0 < x) :
    let b := tight g r (pairOf [1]) (pairOf_whole ⟨rfl,rfl⟩)
    b.charge (b.atom true) (b.atom false) = paired (rate g) (den g r) [1] [] ∧
      ¬ b.charge (fun i ↦ b.atom true i + x*b.atom false i) (b.atom false) ≤
        paired (rate g) (den g r) [1] [] := by
  intro b
  have one : b.charge (b.atom true) (b.atom false) = paired (rate g) (den g r) [1] [] :=
    (charge_atom b true false).trans (tight_test hr _ _ true false)
  have seed : b.charge (b.atom false) (b.atom false) = paired (rate g) (den g r) [] [] :=
    (charge_atom b false false).trans (tight_test hr _ _ false false)
  have part : b.charge (fun i ↦ x*b.atom false i) (b.atom false) =
      x*paired (rate g) (den g r) [] [] := by
    rw [← seed]
    simp only [charge,mul_sum,mul_assoc]
  refine ⟨one,?_⟩
  rw [charge_add_left,one,part,not_le]
  exact lt_add_of_pos_right _ (mul_pos hx (paired_pos hr _ _))

/-- A copy of shape `[0,2]` cannot be assigned to `[1]`. -/
theorem transfer_refused {b : Prices ι} (K : Copies r b Bool) {t : Bool}
    (shape : K.shape t = [0,2]) : ¬ K.prices.Assigned [1] t := by
  intro h
  rcases K.length_eq h with e|e
  · rw [shape] at e
    exact absurd e (by decide)
  · rw [shape] at e
    exact absurd e (by decide)

end
end Domino.Checker.Direct.Cuts.Copy.Controls

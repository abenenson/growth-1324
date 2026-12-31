module

public import Growth1324.Upper.Survival.Values

/-! # Survival from the backward test

The price of an opening is paid by the test at the earliest pending opening that the mask still sees. The history
before it enters only through the last gaps, and `back` bounds each of them for every reserve. The first openings of a
row are paid for by the constant.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-- The recursions of `Reader`, in the form that this proof uses. -/
structure Equations (R : Reader) : Prop where
  descents : DescentEqs R (D R) (H R)
  token_step : ∀ Y i, token R Y i
    = R.q i * token R Y (up i) + (1 - R.q i) * (R.α * Y (down i) + R.s * token R Y (down i))
  free_nil : ∀ i, free R .nil i = 1
  free_node : ∀ A B i, free R (.node A B) i
    = gap R (fun j => free R (A.join B) j - cutLt (fun I J => drop R I (free R (J.join B)) j) A) i
  child_step : ∀ F i, child R F i = free R F i - cutLt (fun I J => drop R I (free R J) i) F

variable {R : Reader}

theorem Equations.gap_eq (e : Equations R) (g : Mask → ℝ) : gap R g = gapVal R (fun _ => g) ⊤ := by
  funext i
  rw [gap, gapVal, tokenVal_top R (bdd_mask g) (e.token_step g)]

/-- The value below a new opening is the value of the process with reserve zero. -/
theorem Equations.child_eq (e : Equations R) (F : Forest) (i : Mask) : child R F i = read R F one 0 i :=
  child_eq_read e.descents e.token_step e.free_nil e.free_node e.child_step F i

/-! ## The backward step -/

/-- The terms of `back` are gaps with a reserve. -/
theorem Equations.back_term (e : Equations R) (g : Mask → ℝ) (i : Mask) (j : ℕ) :
    (if j = 0 then gap R g i else gap R g i - ((drop R .nil)^[j] (gap R g)) i)
      = gapVal R (fun _ => g) (if j = 0 then ⊤ else ((j - 1 : ℕ) : ℕ∞)) i := by
  cases j with
  | zero => simp [e.gap_eq]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, gapVal_reserve,
      e.gap_eq]
    congr 1
    exact congrFun (iterate_total e.descents _ n) i

theorem Equations.le_back (e : Equations R) (g : Mask → ℝ) (i : Mask) {j : ℕ} (hj : j < 10) :
    gapVal R (fun _ => g) (if j = 0 then ⊤ else ((j - 1 : ℕ) : ℕ∞)) i ≤ back R g i := by
  rw [← e.back_term]
  exact le_sup' (fun j => if j = 0 then gap R g i else gap R g i - ((drop R .nil)^[j] (gap R g)) i) (mem_range.2 hj)

/-- `back` bounds a gap for every reserve. -/
theorem Equations.gapVal_le_back (e : Equations R) (g : Mask → ℝ) (m : ℕ∞) (i : Mask) :
    gapVal R (fun _ => g) m i ≤ back R g i := by
  have h0 : gapVal R (fun _ => g) ⊤ i ≤ back R g i := by simpa using e.le_back g i (j := 0) (by decide)
  induction m using ENat.recTopCoe with
  | top => exact h0
  | coe n =>
    by_cases hn : n < 9
    · simpa using e.le_back g i (j := n + 1) (by omega)
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ n by omega)
      have h8 : gapVal R (fun _ => g) 8 i ≤ back R g i := by simpa using e.le_back g i (j := 9) (by decide)
      obtain ⟨a, a0, a1, ha⟩ := fallVal_large e.descents l
      rw [gapVal_reserve] at h8
      rw [gapVal_reserve, ha]
      rcases le_total 0 (fallVal R (gapVal R (fun _ => g) ⊤) 8 i) with hf | hf
      · have := mul_nonneg a0 hf
        linarith
      · have := mul_le_mul_of_nonpos_right a1 hf
        linarith

theorem Equations.back_nonpos (e : Equations R) {g : Mask → ℝ} (h : ∀ i, Site i → g i ≤ 0) (i : Mask) (hi : Site i) :
    back R g i ≤ 0 := by
  refine sup'_le _ _ fun j _ => ?_
  rw [e.back_term]
  have := gapVal_mono R (bdd_mask g) Bdd.zero (fun _ i hi => h i hi) (if j = 0 then ⊤ else ((j - 1 : ℕ) : ℕ∞)) i hi
  rwa [gapVal_zero] at this

theorem Equations.iterate_nonpos (e : Equations R) {g : Mask → ℝ} {k : ℕ}
    (h : ∀ i, Site i → ((back R)^[k] g) i ≤ 0) (l : ℕ) : ∀ i, Site i → ((back R)^[l + k] g) i ≤ 0 := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    intro i hi
    rw [show l + 1 + k = l + k + 1 by omega, Function.iterate_succ_apply']
    exact e.back_nonpos ih i hi

/-! ## The price of one opening -/

theorem site_zero : Site 0 := by
  unfold Site
  decide

/-- An opening never raises the value. -/
theorem run_open_le (x : List (Fin 2)) : run R (x ++ [0]) ones ⊤ [] 0 ≤ run R x ones ⊤ [] 0 := by
  rw [run_append]
  refine run_mono R x (sbdd_ones.run R [0]) sbdd_ones (fun m st i _ => ?_) ⊤ [] 0 site_zero
  exact gapVal_le R zero_le_one bdd_one (fun _ _ => le_rfl) m i

/-- After enough openings the test pays for the next one. -/
theorem Equations.open_le (e : Equations R) {k : ℕ} (hk : Passes R k) (x : List (Fin 2)) (hx : k + 8 ≤ x.count 0) :
    run R (x ++ [0]) ones ⊤ [] 0 ≤ R.r (maskFrom 0 x) * run R x ones ⊤ [] 0 := by
  by_cases hm : maskFrom 0 x = 0
  · rw [hm, R.r_zero, one_mul]
    exact run_open_le x
  obtain ⟨y, F, t, hxy, hb, hs⟩ := recent_split x hm
  set r := R.r (maskFrom 0 x) with hr
  set B := complete .nil (F :: t) with hB
  have hsB : size B = size F + vertices t + 1 := by
    rw [hB, size_complete, vertices]
    simp only [size]
    omega
  let K := run R (pre t ++ enc F ++ [0]) ones
  let L := run R (pre t ++ enc F) ones
  have bK : SBdd K := sbdd_ones.run R _
  have bL : SBdd L := sbdd_ones.run R _
  let g : Mask → ℝ := fun j => child R B j - r * child R (trim B) j
  have hK : ∀ m st i, K m st i = read R B one m i := by
    refine run_complete (n := (F :: t).length) ?_
    have := enc_complete (F :: t) .nil
    simpa [pre, enc] using this
  have hL : ∀ m st i, L m st i = read R (trim B) one m i := by
    refine run_complete (n := t.length) ?_
    rw [hB, trim_complete_leaf]
    exact enc_complete t F
  have hstep : ∀ m st i, Site i → run R [0] (K - r • L) m st i ≤ back R g i := by
    intro m st i _
    refine le_of_eq_of_le ?_ (e.gapVal_le_back g m i)
    rw [run_open, run_nil]
    change gapVal R (fun m' j => (K - r • L) 0 (m' :: st) j) m i = gapVal R (fun _ => g) m i
    congr 1
    funext m' j
    change K 0 (m' :: st) j - r * L 0 (m' :: st) j = child R B j - r * child R (trim B) j
    rw [hK, hL, e.child_eq, e.child_eq]
  have hcount : x.count 0 = y.count 0 + 1 + (size F + vertices t) := by
    rw [hxy]
    simp [count_enc, count_pre]
    omega
  have hg : ∀ i, Site i → ((back R)^[k] g) i ≤ 0 := by
    intro i hi
    have := hk B (fun h0 => by rw [h0] at hsB; simp [size] at hsB) (by omega) i hi
    rwa [hb] at this
  have h1 := run_le_iterate (S := back R) (fun g m i _ => e.gapVal_le_back g m i) y ((bK.sub_smul bL r).run R [0]) hstep
    ⊤ [] 0 site_zero
  rw [← Function.iterate_succ_apply (back R)] at h1
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show k ≤ y.count 0 + 1 by omega)
  rw [show (y.count 0).succ = l + k by omega] at h1
  have h2 := h1.trans (e.iterate_nonpos hg l 0 site_zero)
  rw [← run_append, run_sub_smul R _ bK bL] at h2
  have e1 : run R (y ++ [0]) K = run R (x ++ [0]) ones := by
    rw [← run_append, hxy]
    simp
  have e2 : run R (y ++ [0]) L = run R x ones := by
    rw [← run_append, hxy]
    simp
  rw [e1, e2] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
  linarith

/-! ## All openings -/

theorem price_open (x : List (Fin 2)) : ∀ i, price R i (x ++ [0]) = price R i x * R.r (maskFrom i x) := by
  induction x with
  | nil => intro i; simp [price, maskFrom]
  | cons a x ih =>
    intro i
    rcases fin2_cases a with rfl | rfl
    · change R.r i * price R (up i) (x ++ [0]) = R.r i * price R (up i) x * R.r (maskFrom (up i) x)
      rw [ih]
      ring
    · exact ih (down i)

theorem price_close (x : List (Fin 2)) : ∀ i, price R i (x ++ [1]) = price R i x := by
  induction x with
  | nil => intro i; rfl
  | cons a x ih =>
    intro i
    rcases fin2_cases a with rfl | rfl
    · change R.r i * price R (up i) (x ++ [1]) = R.r i * price R (up i) x
      rw [ih]
    · exact ih (down i)

theorem run_closing (x : List (Fin 2)) : run R (x ++ [1]) ones = run R x ones := by
  rw [run_append]
  exact congrArg _ (run_closings (R := R) 1)

theorem Equations.survival (e : Equations R) {k : ℕ} (hk : Passes R k) : ∃ C, 0 < C ∧ SurvivalBound R C := by
  obtain ⟨j, -, hj⟩ := exists_min_image univ R.r univ_nonempty
  set c := R.r j with hc
  have c0 : 0 < c := R.r_pos j
  have c1 : c ≤ 1 := R.r_le j
  have key : ∀ x : List (Fin 2), run R x ones ⊤ [] 0 * c ^ min (x.count 0) (k + 8) ≤ price R 0 x := by
    intro x
    induction x using List.reverseRecOn with
    | nil => simp [run_nil, ones, price]
    | append_singleton x a ih =>
      rcases fin2_cases a with rfl | rfl
      · have hr := hj (maskFrom 0 x) (mem_univ _)
        have hr0 := R.r_pos (maskFrom 0 x)
        rw [price_open, List.count_append]
        change run R (x ++ [0]) ones ⊤ [] 0 * c ^ min (x.count 0 + 1) (k + 8) ≤ _
        by_cases hx : k + 8 ≤ x.count 0
        · rw [min_eq_right hx] at ih
          rw [min_eq_right (by omega)]
          calc run R (x ++ [0]) ones ⊤ [] 0 * c ^ (k + 8)
              ≤ R.r (maskFrom 0 x) * run R x ones ⊤ [] 0 * c ^ (k + 8) :=
                mul_le_mul_of_nonneg_right (e.open_le hk x hx) (pow_pos c0 _).le
            _ = R.r (maskFrom 0 x) * (run R x ones ⊤ [] 0 * c ^ (k + 8)) := by ring
            _ ≤ R.r (maskFrom 0 x) * price R 0 x := mul_le_mul_of_nonneg_left ih hr0.le
            _ = _ := mul_comm _ _
        · rw [min_eq_left (by omega)] at ih
          rw [min_eq_left (by omega)]
          calc run R (x ++ [0]) ones ⊤ [] 0 * c ^ (x.count 0 + 1)
              ≤ run R x ones ⊤ [] 0 * c ^ (x.count 0 + 1) :=
                mul_le_mul_of_nonneg_right (run_open_le x) (pow_pos c0 _).le
            _ = run R x ones ⊤ [] 0 * c ^ x.count 0 * c := by ring
            _ ≤ price R 0 x * c := mul_le_mul_of_nonneg_right ih c0.le
            _ ≤ price R 0 x * R.r (maskFrom 0 x) := by
                refine mul_le_mul_of_nonneg_left hr (le_trans ?_ ih)
                exact mul_nonneg (run_one_nonneg R x ⊤ [] 0) (pow_pos c0 _).le
      · rw [run_closing, price_close, List.count_append]
        exact ih
  refine ⟨(c ^ (k + 8))⁻¹, by positivity, fun T x => (legal_sum_le R T x).trans ?_⟩
  have hn := run_one_nonneg R x ⊤ [] 0
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hn) (key x)
  exact pow_le_pow_of_le_one c0.le c1 (min_le_right _ _)

/-! ## The link to the definitions -/

theorem sum_map_apply (l : List (Forest × Forest)) (f : Forest × Forest → Mask → ℝ) (i : Mask) :
    (l.map f).sum i = (l.map fun p => f p i).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Pi.add_apply, ih]

theorem filter_eq_cutLt (F : Forest) (T : Forest → Forest → Mask → ℝ) (i : Mask) :
    (((cuts F).filter fun p => p.2 ≠ .nil).map fun p => T p.1 p.2).sum i = cutLt (fun I J => T I J i) F := by
  rw [sum_map_apply, sum_filter_map, cutLt, cutSum]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  by_cases hp : p.2 = .nil <;> simp [hp]

theorem descentEqs (R : Reader) : DescentEqs R (D R) (H R) where
  zero_nil := D_zero_nil R
  zero_ne _ i hF := D_zero_of_ne R hF i
  succ := D_succ R
  nil := H_nil R
  node g c f i := H_node R g c f i

theorem equations (R : Reader) : Equations R where
  descents := descentEqs R
  token_step := token_eq R
  free_nil i := by rw [free_nil]; rfl
  free_node A B i := by
    rw [free_node]
    congr 1
    funext j
    rw [Pi.sub_apply, filter_eq_cutLt A fun I J => drop R I (free R (J.join B))]
  child_step F i := by rw [child_eq, Pi.sub_apply, filter_eq_cutLt F fun I J => drop R I (free R J)]

end Growth1324.Upper.Survival

namespace Growth1324.Upper

/-- If the backward test passes, the survival bound holds for all first rows. -/
theorem survivalStep : SurvivalStep := fun R _ hk => (Survival.equations R).survival hk

end Growth1324.Upper

module

public import Growth1324.Lower.EndpointTransfer
public import Growth1324.Lower.VectorSupport.Contribution

@[expose] public section

/-!
# Positive support and the interior limit

`Support.two_steps` and `Support.orbit_bound` use the exact update.
`Support.supersolution` applies the lower circuit only at the resulting
fixed point. The bound on log loss uses natural logarithms, with an
equivalent loss in bits. The specialization to 128 needs a size check.
-/
namespace Growth1324.Lower.VectorSupport
open BlockRenewal EndpointTransfer Filter Topology
noncomputable section
variable {S : Model} {p : ℝ} {E : Approximation S p}

/-- Monotonicity only between two admissible inputs at the limiting table. -/
def Increasing (E : Approximation S p) : Prop :=
  ∀ v w, S.Interior v → S.Interior w → v ≤ w → S.step E.limit v ≤ S.step E.limit w

/-- Componentwise supremum of the exact finite iterates. -/
def vector (E : Approximation S p) (i : S.Coord) : ℝ := ⨆ n : ℕ, S.orbit E.limit n i

private theorem orbit_succ (E : Approximation S p) (n : ℕ) :
    S.orbit E.limit (n+1) = S.step E.limit (S.orbit E.limit n) :=
  Function.iterate_succ_apply' _ _ _

theorem orbit_mono (ctl : S.Control E.limit) (inc : Increasing E) :
    Monotone (S.orbit E.limit) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (ctl.2 1).1.1
  | succ n ih =>
    exact (orbit_succ E n).trans_le ((inc _ _ (ctl.2 n).1 (ctl.2 (n+1)).1 ih).trans_eq
      (orbit_succ E (n+1)).symm)

private theorem flat_bound {v : S.Coord → ℝ} (hv : S.Interior v) (j : Fin S.m) :
    v (S.flats j) ≤ 1 :=
  (Finset.single_le_sum (f := fun a => v (S.flats a))
    (fun a _ => hv.1 (S.flats a)) (Finset.mem_univ j)).trans hv.2.le

private theorem dyadic {m n t : ℕ} (lo : 1/4 ≤ p) (hi : p < 1/2)
    (hn : n ≤ m) (ht : t ≤ m) :
    (1/2 : ℝ)^(8+5*m) ≤ p^(4+2*n) * (1-p)^t := by
  calc
    (1/2 : ℝ)^(8+5*m) ≤ (1/2 : ℝ)^(2*(4+2*n)+t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (1/4 : ℝ)^(4+2*n) * (1/2 : ℝ)^t := by
      rw [pow_add, pow_mul, show (1/2 : ℝ)^2 = 1/4 by norm_num]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) lo _)
      (pow_le_pow_left₀ (by norm_num) (by linarith : 1/2 ≤ 1-p) _)
      (by positivity) (pow_nonneg (by linarith) _)

namespace Support
variable (W : Support E)

/-- Both the actual cost of the two updates and a uniform minimum. -/
theorem two_steps (ctl : S.Control E.limit) (lo : 1/4 ≤ p) (hi : p < 1/2)
    (i : S.Coord) :
    (1/2 : ℝ)^(8+5*S.m) ≤
      p^(4+2*vertices W.B.D (W.B.coord i).val) * (1-p)^(W.B.coord i).val.length ∧
    p^(4+2*vertices W.B.D (W.B.coord i).val) * (1-p)^(W.B.coord i).val.length ≤
      S.orbit E.limit 2 i := by
  have hp : 0 < p := by linarith
  have hp' : p < 1 := by linarith
  have hm : S.m = W.B.D.m := by simpa using Fintype.card_congr W.B.lengths
  have hb := (W.B.coord i).property.2.1.trans_eq hm.symm
  refine ⟨dyadic lo hi hb ((length_bound _ _).trans hb), ?_⟩
  have pair : p^4 ≤ S.orbit E.limit 1 S.pair := by
    rw [orbit_succ E 0]
    exact W.first hp hp' (ctl.2 0).1
  rw [orbit_succ E 1]
  refine le_trans ?_ (W.second hp hp' (ctl.2 1).1 i)
  rw [pow_add, mul_comm (p^4), mul_assoc, mul_comm (p^4)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left pair (pow_nonneg (sub_nonneg.mpr hp'.le) _)) (pow_nonneg hp.le _)

/-- The zero exponent gives the direct flat bound. Otherwise the next
flat bounds the current coordinate with this positive feedback factor. -/
theorem orbit_bound (ctl : S.Control E.limit) (hp : p < 1) (i : S.Coord) (n : ℕ) :
    S.orbit E.limit n i ≤
      1 / ((1-p)^extra W.B.D (W.B.coord i).val * E.limit S.ss ^ extra W.B.D (W.B.coord i).val) := by
  by_cases z : extra W.B.D (W.B.coord i).val = 0
  · rw [z, pow_zero, pow_zero, one_mul, div_one]
    obtain ⟨j, rfl⟩ := W.flat_of_zero i z
    exact flat_bound (ctl.2 n).1 j
  · obtain ⟨j,_,ret⟩ := W.feedback hp i rfl (Nat.pos_of_ne_zero z)
    apply (le_div_iff₀' (mul_pos (pow_pos (sub_pos.mpr hp) _) (pow_pos E.positive _))).mpr
    refine (ret _ (ctl.2 n).1).trans ?_
    rw [← orbit_succ]
    exact flat_bound (ctl.2 (n+1)).1 j

include W

private theorem bounded (ctl : S.Control E.limit) (hp : p < 1) (i : S.Coord) :
    BddAbove (Set.range fun n => S.orbit E.limit n i) := by
  let k := extra W.B.D (W.B.coord i).val
  refine ⟨1 / ((1-p)^k * E.limit S.ss ^ k), ?_⟩
  rintro _ ⟨n,rfl⟩
  exact W.orbit_bound ctl hp i n

/-- The second limit is in time, with the coefficient vector fixed. -/
theorem convergence (ctl : S.Control E.limit) (hp : p < 1) (inc : Increasing E) :
    Tendsto (S.orbit E.limit) atTop (𝓝 (vector E)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_atTop_ciSup (fun _ _ h => orbit_mono ctl inc h i) (W.bounded ctl hp i)

/-- Preserve the entire uniform gap before invoking continuity. -/
theorem fixed (ctl : S.Control E.limit) (reg : E.Regular) (hp : p < 1) (inc : Increasing E) :
    E.limit S.ss ≤ 1 - S.mass (vector E) ∧ S.Interior (vector E) ∧
      S.step E.limit (vector E) = vector E := by
  have ht := W.convergence ctl hp inc
  have hm : Tendsto (fun n => S.mass (S.orbit E.limit n)) atTop (𝓝 (S.mass (vector E))) :=
    tendsto_finsetSum (f := fun j n => S.orbit E.limit n (S.flats j))
      (a := fun j => vector E (S.flats j)) Finset.univ
      (fun j _ => tendsto_pi_nhds.mp ht (S.flats j))
  have gap : E.limit S.ss ≤ 1 - S.mass (vector E) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.sub hm)
      (fun n => (ctl.2 n).2)
  have hv : S.Interior (vector E) :=
    ⟨fun i => (show 0 ≤ S.orbit E.limit 0 i from le_rfl).trans (le_ciSup (W.bounded ctl hp i) 0),
      sub_pos.mp (E.positive.trans_le gap)⟩
  refine ⟨gap,hv,?_⟩
  have within : Tendsto (fun n => (E.limit, S.orbit E.limit n)) atTop
      (𝓝[E.domain] (E.limit, vector E)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ht,
      Eventually.of_forall fun n => ⟨Or.inl rfl,(ctl.2 n).1⟩⟩
  have hs : Tendsto (fun n => S.orbit E.limit (n+1)) atTop
      (𝓝 (S.step E.limit (vector E))) := by
    simp only [orbit_succ E]
    exact (reg.continuous _ ⟨Or.inl rfl,hv⟩).tendsto.comp within
  exact tendsto_nhds_unique hs (ht.comp (tendsto_add_atTop_nat 1))

theorem component (ctl : S.Control E.limit) (lo : 1/4 ≤ p) (hi : p < 1/2)
    (i : S.Coord) : (1/2 : ℝ)^(8+5*S.m) ≤ vector E i :=
  (W.two_steps ctl lo hi i).1.trans ((W.two_steps ctl lo hi i).2.trans
    (le_ciSup (W.bounded ctl (by linarith) i) 2))

end Support

/-- Natural log loss from an anchor in (0,1], also expressed in bits. -/
theorem log_loss {x a : ℝ} {b : ℕ} (hx : (1/2 : ℝ)^b ≤ x) (ha : 0 < a) (ha' : a ≤ 1) :
    Real.log a - Real.log x ≤ (b : ℝ) * Real.log 2 ∧
    Real.log (a/x) / Real.log 2 ≤ (b : ℝ) := by
  have h0 : 0 < (1/2 : ℝ)^b := by positivity
  have h := Real.log_le_log h0 hx
  rw [Real.log_pow, one_div, Real.log_inv, mul_neg] at h
  have he : Real.log a - Real.log x ≤ (b : ℝ) * Real.log 2 := by
    linarith [Real.log_nonpos ha.le ha']
  refine ⟨he, (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr ?_⟩
  rw [Real.log_div ha.ne' (h0.trans_le hx).ne']
  exact he

/-- Consequences at a single fixed point. The lower map is never iterated. -/
structure Solution (E : Approximation S p) (G : (S.Coord → ℝ) → S.Coord → ℝ) : Prop where
  increasing : Monotone (S.orbit E.limit)
  converges : Tendsto (S.orbit E.limit) atTop (𝓝 (vector E))
  gap : E.limit S.ss ≤ 1 - S.mass (vector E)
  interior : S.Interior (vector E)
  fixed : S.step E.limit (vector E) = vector E
  lower : ∀ i, (1/2 : ℝ)^(8+5*S.m) ≤ vector E i
  positive : ∀ i, 0 < vector E i
  supersolution : 0 ≤ G (vector E) ∧ G (vector E) ≤ vector E

variable {G : (S.Coord → ℝ) → S.Coord → ℝ}

/-- The weak rate at this same price supplies control via the endpoint
theorem. G may discard any terms, including support witnesses. -/
theorem Support.supersolution (W : Support E) (reg : E.Regular) (inc : Increasing E)
    (lo : 1/4 ≤ p) (hi : p < 1/2) (rate : Growth1324.Forest.Strip.L ≤ 1 / p^2)
    (lower : ∀ v, S.Interior v → 0 ≤ G v ∧ G v ≤ S.step E.limit v) : Solution E G := by
  have ctl := (E.endpoint reg hi rate).1
  have hp : p < 1 := by linarith
  obtain ⟨gap,hv,fix⟩ := W.fixed ctl reg hp inc
  have h := W.component ctl lo hi
  exact ⟨orbit_mono ctl inc, W.convergence ctl hp inc, gap, hv, fix, h,
    fun i => lt_of_lt_of_le (by positivity) (h i), (lower _ hv).1, (lower _ hv).2.trans_eq fix⟩

theorem Solution.loss (h : Solution E G) (i : S.Coord) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Real.log a - Real.log (vector E i) ≤ ((8+5*S.m : ℕ) : ℝ) * Real.log 2 ∧
    Real.log (a / vector E i) / Real.log 2 ≤ ((8+5*S.m : ℕ) : ℝ) :=
  log_loss (h.lower i) ha ha'

theorem Solution.loss128 (h : Solution E G) (size : 8+5*S.m ≤ 128) (i : S.Coord)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (1/2 : ℝ)^128 ≤ vector E i ∧
    Real.log a - Real.log (vector E i) ≤ 128 * Real.log 2 ∧
    Real.log (a / vector E i) / Real.log 2 ≤ 128 := by
  have le := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) size).trans (h.lower i)
  exact ⟨le, by simpa only [Nat.cast_ofNat] using log_loss le ha ha'⟩

/-- Coordinatewise natural log ratios for a vector of input anchors. -/
theorem Solution.anchor (h : Solution E G) (a : S.Coord → ℝ)
    (ha : ∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) (i : S.Coord) :
    -((8+5*S.m : ℕ) : ℝ) ≤ Real.log (vector E i / a i) := by
  have le : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have bound := (h.loss i (ha i).1 (ha i).2).1.trans (mul_le_of_le_one_right
    (Nat.cast_nonneg _) le)
  rw [Real.log_div (h.positive i).ne' (ha i).1.ne']
  linarith

theorem Solution.anchor128 (h : Solution E G) (size : 8+5*S.m ≤ 128)
    (a : S.Coord → ℝ) (ha : ∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) (i : S.Coord) :
    -128 ≤ Real.log (vector E i / a i) := by
  exact le_trans (neg_le_neg (by exact_mod_cast size)) (h.anchor a ha i)

end
end Growth1324.Lower.VectorSupport

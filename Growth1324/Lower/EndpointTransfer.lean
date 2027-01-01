module

public import Growth1324.Lower.AlignedTransfer

@[expose] public section

/-!
# Finite steps at the endpoint

The library index tends to infinity with the step number fixed. At each
finite library the *successor* bounds the singleton, so the gap estimate
at the current step survives the limit before we evaluate the next step.
-/
namespace Growth1324.Lower.EndpointTransfer
open BlockRenewal AlignedTransfer Filter Topology
noncomputable section

/-- Fixed coordinates and the exact update at a fixed shuffle price.
Keys label the finitely many output/input entries of the true tree table
needed by this update. The key `ss` labels the singleton diagonal. -/
structure Model where
  Coord : Type
  Key : Type
  finiteCoord : Finite Coord
  finiteKey : Finite Key
  m : ℕ
  bound : 2 ≤ m
  flats : Fin m → Coord
  pair : Coord
  ss : Key
  step : (Key → ℝ) → (Coord → ℝ) → Coord → ℝ

namespace Model
variable (S : Model)

def single := S.flats ⟨0, by have := S.bound; omega⟩

def mass (v : S.Coord → ℝ) : ℝ := ∑ j, v (S.flats j)

def Interior (v : S.Coord → ℝ) : Prop := 0 ≤ v ∧ S.mass v < 1

/-- The orbit is defined by ordinary finite iteration even outside the
domain of the estimates. Membership in that domain must be proved. -/
def orbit (t : S.Key → ℝ) (n : ℕ) := (S.step t)^[n] 0

/-- One and the same positive diagonal entry bounds every finite gap. -/
def Control (t : S.Key → ℝ) : Prop :=
  0 < t S.ss ∧ ∀ n, S.Interior (S.orbit t n) ∧ t S.ss ≤ 1 - S.mass (S.orbit t n)

end Model

/-- One library, with the concrete test and kernel used in the finite
argument. The equivalence is onto the actual supported lists. The length
equivalence preserves the number of singleton trees, including length one.
The alphabet may stay constant as the radius increases. -/
structure Stage (S : Model) (p : ℝ) where
  D : Library
  coord : S.Coord ≃ Index D
  lengths : Fin S.m ≃ Fin D.m
  length_eq : ∀ j, (lengths j).val = j.val
  flat_eq : ∀ j, coord (S.flats j) = flat (lengths j)
  pair_eq : coord S.pair = doubleton D
  output : S.Key → D.shape
  input : S.Key → D.shape
  output_ss : output S.ss = D.single
  input_ss : input S.ss = D.single
  r : ℝ
  pos : 0 < r
  lt : r < p
  Q : Test D
  legal : Excludes Q
  A : Vec D → Vec D
  admissible : Admissible Q p A
  P : Kernel D
  lower : Lowering P (tensor (T D r))

variable {S : Model} {p : ℝ}
namespace Stage
variable (B : Stage S p)

def coeff (k : S.Key) := T B.D B.r (B.output k) (B.input k)

theorem coeff_ss : B.coeff S.ss = T B.D B.r B.D.single B.D.single := by
  rw [coeff, B.output_ss, B.input_ss]

def pull (v : Vec B.D) (i : S.Coord) := v (B.coord i)

theorem pull_zero : B.pull 0 = 0 := rfl

theorem mass_pull (v : Vec B.D) : S.mass (B.pull v) = U v := by
  unfold Model.mass pull U
  simp only [B.flat_eq, tsum_fintype]
  exact B.lengths.sum_comp (fun j => v (flat j))

/-- Only a one-step identity on admissible inputs is required. -/
def Represents : Prop :=
  ∀ v : Vec B.D, (∀ i, 0 ≤ v i) → U v < 1 →
    S.step B.coeff (B.pull v) = B.pull (applyKernel B.P (B.A v))

/-- Transport the finite family, including its strict flat bound, by induction. -/
theorem compare (rep : B.Represents) (fam : Family p) (n : ℕ) :
    S.orbit B.coeff n = B.pull (projected B.P B.A n) ∧ S.Interior (S.orbit B.coeff n) := by
  have ok := fam B.D B.Q B.legal B.r B.pos B.lt B.A B.admissible B.P B.lower
  have eq : S.orbit B.coeff n = B.pull (projected B.P B.A n) := by
    induction n with
    | zero => exact B.pull_zero.symm
    | succ n ih =>
      unfold Model.orbit at ih ⊢
      rw [Function.iterate_succ_apply', ih, projected]
      exact rep _ (ok n).1.projected_nonneg (ok n).2
  refine ⟨eq, ?_⟩
  rw [eq]
  exact ⟨fun i => (ok n).1.projected_nonneg (B.coord i), by rw [B.mass_pull]; exact (ok n).2⟩

end Stage

/-- Componentwise convergence of the actual entries, along just one
sequence of libraries and radii. No orbit occurs in these hypotheses. -/
structure Approximation (S : Model) (p : ℝ) where
  stage : ℕ → Stage S p
  represents : ∀ i, (stage i).Represents
  increasing : Monotone (fun i => (stage i).r)
  radius : Tendsto (fun i => (stage i).r) atTop (𝓝 p)
  limit : S.Key → ℝ
  entries : ∀ k, Tendsto (fun i => (stage i).coeff k) atTop (𝓝 (limit k))
  positive : 0 < limit S.ss

namespace Approximation
variable (E : Approximation S p)

/-- Only the actual coefficient vectors, with interior input vectors. -/
def domain : Set ((S.Key → ℝ) × (S.Coord → ℝ)) :=
  {z | (z.1 = E.limit ∨ ∃ i, z.1 = (E.stage i).coeff) ∧ S.Interior z.2}

/-- Pointwise assumptions on the exact map. The singleton lower bound
is the contribution of the X-only primitive with its full trailing factor. -/
structure Regular : Prop where
  nonneg : ∀ t v, (t, v) ∈ E.domain → 0 ≤ S.step t v
  continuous : ContinuousOn (fun z => S.step z.1 z.2) E.domain
  singleton : ∀ t v, (t, v) ∈ E.domain → t S.ss / (1 - S.mass v) ≤ S.step t v S.single

/-- Use a successor only in a finite library. Multiplication clears the
denominator while it is known to be positive. -/
theorem finite_gap (reg : E.Regular) (fam : Family p) (i n : ℕ) :
    (E.stage i).coeff S.ss ≤ 1 - S.mass (S.orbit (E.stage i).coeff n) := by
  let t := (E.stage i).coeff
  let v := S.orbit t n
  have hv : S.Interior v := ((E.stage i).compare (E.represents i) fam n).2
  have hw : S.Interior (S.step t v) := by
    have h := ((E.stage i).compare (E.represents i) fam (n+1)).2
    rw [Model.orbit, Function.iterate_succ_apply'] at h
    exact h
  have one : S.step t v S.single ≤ S.mass (S.step t v) :=
    Finset.single_le_sum (f := fun j => S.step t v (S.flats j))
      (fun j _ => hw.1 (S.flats j))
      (Finset.mem_univ (⟨0, by have := S.bound; omega⟩ : Fin S.m))
  have gap := sub_pos.mpr hv.2
  have low := reg.singleton t v ⟨Or.inr ⟨i, rfl⟩, hv⟩
  calc
    t S.ss ≤ S.step t v S.single * (1 - S.mass v) := (div_le_iff₀ gap).mp low
    _ ≤ 1 * (1 - S.mass v) := mul_le_mul_of_nonneg_right (one.trans hw.2.le) gap.le
    _ = 1 - S.mass v := one_mul _

/-- A fixed number of applications converges, with a strict endpoint
bound already at that step. No continuity at the boundary is used. -/
theorem at_step (reg : E.Regular) (fam : Family p) (n : ℕ) :
    Tendsto (fun i => S.orbit (E.stage i).coeff n) atTop (𝓝 (S.orbit E.limit n)) ∧
    S.Interior (S.orbit E.limit n) ∧ E.limit S.ss ≤ 1 - S.mass (S.orbit E.limit n) := by
  have close : ∀ k : ℕ,
      Tendsto (fun i => S.orbit (E.stage i).coeff k) atTop (𝓝 (S.orbit E.limit k)) →
      0 ≤ S.orbit E.limit k →
      S.Interior (S.orbit E.limit k) ∧ E.limit S.ss ≤ 1 - S.mass (S.orbit E.limit k) := by
    intro k hk hn
    have hm : Tendsto (fun i => S.mass (S.orbit (E.stage i).coeff k)) atTop
        (𝓝 (S.mass (S.orbit E.limit k))) :=
      tendsto_finsetSum (f := fun j i => S.orbit (E.stage i).coeff k (S.flats j))
        (a := fun j => S.orbit E.limit k (S.flats j)) Finset.univ
        (fun j _ => tendsto_pi_nhds.mp hk (S.flats j))
    have gap : E.limit S.ss ≤ 1 - S.mass (S.orbit E.limit k) :=
      le_of_tendsto_of_tendsto' (E.entries S.ss) (tendsto_const_nhds.sub hm)
        (fun i => E.finite_gap reg fam i k)
    exact ⟨⟨hn, sub_pos.mp (E.positive.trans_le gap)⟩, gap⟩
  induction n with
  | zero =>
    exact ⟨tendsto_const_nhds, close 0 tendsto_const_nhds le_rfl⟩
  | succ n ih =>
    have hmem : (E.limit, S.orbit E.limit n) ∈ E.domain := ⟨Or.inl rfl, ih.2.1⟩
    have ht : Tendsto (fun i => (E.stage i).coeff) atTop (𝓝 E.limit) :=
      tendsto_pi_nhds.mpr E.entries
    have within : Tendsto (fun i => ((E.stage i).coeff, S.orbit (E.stage i).coeff n))
        atTop (𝓝[E.domain] (E.limit, S.orbit E.limit n)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds ih.1, Eventually.of_forall fun i =>
        ⟨Or.inr ⟨i, rfl⟩, ((E.stage i).compare (E.represents i) fam n).2⟩⟩
    have hnext : Tendsto (fun i => S.orbit (E.stage i).coeff (n+1)) atTop
        (𝓝 (S.orbit E.limit (n+1))) := by
      simp only [Model.orbit, Function.iterate_succ_apply']
      exact (reg.continuous _ hmem).tendsto.comp within
    refine ⟨hnext, close (n+1) hnext ?_⟩
    rw [Model.orbit, Function.iterate_succ_apply']
    exact reg.nonneg _ _ hmem

/-- Endpoint control follows from the finite family alone. -/
theorem control (reg : E.Regular) (fam : Family p) : S.Control E.limit :=
  ⟨E.positive, fun n => (E.at_step reg fam n).2⟩

/-- The weak upper rate at the shuffle price supplies the entire family.
Only the upper end of the price interval is needed here. -/
theorem endpoint (reg : E.Regular) (hi : p < 1/2) (rate : Growth1324.Forest.Strip.L ≤ 1 / p^2) :
    S.Control E.limit ∧ ∀ n, Tendsto (fun i => S.orbit (E.stage i).coeff n)
      atTop (𝓝 (S.orbit E.limit n)) := by
  have fam := family (hi.trans (by norm_num)) rate
  exact ⟨E.control reg fam, fun n => (E.at_step reg fam n).1⟩

/-- A failure for this particular limit suffices to contradict the family. -/
theorem obstruction (reg : E.Regular) (fails : ¬ S.Control E.limit) : Obstruction p :=
  fun _ _ _ fam => fails (E.control reg fam)

/-- Negating strict growth supplies the weak rate at exactly the same price. -/
theorem strict_growth (reg : E.Regular) (hi : p < 1/2) (fails : ¬ S.Control E.limit) :
    1 / p^2 < Growth1324.Forest.Strip.L :=
  lt_of_not_ge fun rate => fails (E.endpoint reg hi rate).1

variable {a q : ℕ}

/-- Rational-price discharge, conditional only on the data and failed control. -/
theorem strict_rate (F : Approximation S ((a : ℝ) / q)) (reg : F.Regular)
    (ha : 0 < a) (hq : 0 < q) (lo : 1/4 ≤ (a : ℝ) / q) (hi : (a : ℝ) / q < 1/2)
    (fails : ¬ S.Control F.limit) : (q : ℝ)^2 / (a : ℝ)^2 < Growth1324.Forest.Strip.L :=
  AlignedTransfer.strict_rate ha hq lo hi (F.obstruction reg fails)

/-- The same strict lower bound on the ordinary root limit. -/
theorem ordinary_limit (F : Approximation S ((a : ℝ) / q)) (reg : F.Regular)
    (ha : 0 < a) (hq : 0 < q) (lo : 1/4 ≤ (a : ℝ) / q) (hi : (a : ℝ) / q < 1/2)
    (fails : ¬ S.Control F.limit) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      (q : ℝ)^2 / (a : ℝ)^2 < L :=
  AlignedTransfer.ordinary_limit ha hq lo hi (F.obstruction reg fails)

end Approximation

end
end Growth1324.Lower.EndpointTransfer

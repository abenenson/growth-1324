module

public import Growth1324.Lower.AlignedTransfer.Evaluation

@[expose] public section

/-! The price stays fixed during the iteration. Only the true tree base
uses the smaller radius. No bound on a trajectory is part of the input. -/
namespace Growth1324.Lower.AlignedTransfer
open BlockRenewal DecoratedStacks
open scoped ENNReal
noncomputable section

abbrev Vec (D : Library) := Index D → ℝ
abbrev Kernel (D : Library) := List D.shape → List D.shape → ℝ
variable {D : Library} {Q : Test D} {r p : ℝ} {A : Vec D → Vec D} {P : Kernel D}

/-- Lower bound on the primitive numerator before the trailing geometric factor. -/
def Numerator (Q : Test D) (p : ℝ) (c : ℝ → Vec D → Vec D) : Prop :=
  ∀ v : Vec D, (∀ J, 0 ≤ v J) → U v < 1 →
    ∀ I, 0 ≤ c p v I ∧ ENNReal.ofReal (c p v I) ≤ C Q p v I

/-- Allowed complete input weights, including the trailing factor. -/
def Admissible (Q : Test D) (p : ℝ) (A : Vec D → Vec D) : Prop :=
  ∀ v : Vec D, (∀ J, 0 ≤ v J) → U v < 1 →
    (∀ I, 0 ≤ A v I) ∧ PrimitiveBound Q p v (A v)

def weighted (c : ℝ → Vec D → Vec D) (p : ℝ) (g : ℝ → ℝ) (v : Vec D) (I : Index D) :=
  c p v I * g (U v)

theorem Numerator.factor {c : ℝ → Vec D → Vec D} (hc : Numerator Q p c)
    {g : ℝ → ℝ} (hg : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ g t ∧ g t ≤ (1-t)⁻¹) :
    Admissible Q p (weighted c p g) := by
  intro v hv hu
  obtain ⟨lo,hi⟩ := hg (U v) (tsum_nonneg fun j => hv (flat j)) hu
  refine ⟨fun I => mul_nonneg (hc v hv hu I).1 lo, ?_⟩
  intro I
  change ENNReal.ofReal (c p v I * g (U v)) ≤ _
  rw [ENNReal.ofReal_mul (hc v hv hu I).1]
  exact mul_le_mul (hc v hv hu I).2 (ENNReal.ofReal_le_ofReal hi) zero_le zero_le

theorem Numerator.exactFactor {c : ℝ → Vec D → Vec D} (hc : Numerator Q p c) :
    Admissible Q p (weighted c p (fun t => (1-t)⁻¹)) :=
  hc.factor fun _ _ ht => ⟨(inv_pos.mpr (sub_pos.mpr ht)).le, le_rfl⟩

/-- The first n terms give a separate lower polynomial, including n = 32. -/
theorem Numerator.polynomial {c : ℝ → Vec D → Vec D} (hc : Numerator Q p c) (n : ℕ) :
    Admissible Q p (weighted c p (fun t => ∑ j ∈ Finset.range n, t ^ j)) := by
  apply hc.factor
  intro t ht hu
  refine ⟨Finset.sum_nonneg (fun j _ => pow_nonneg ht j), ?_⟩
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hu), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg ht n)

/-- The exact tensor acts on the same supported vector space as any lowering. -/
def fullMap (r : ℝ) (A : Vec D → Vec D) (v : Vec D) :=
  applyKernel (tensor (T D r)) (A v)

def cutMap (K : D.shape → D.shape → ℝ) (A : Vec D → Vec D) (v : Vec D) :=
  applyKernel (restricted D.order K D.m) (A v)

def projected (P : Kernel D) (A : Vec D → Vec D) : ℕ → Vec D
  | 0 => 0
  | n+1 => applyKernel P (A (projected P A n))

def sourceAt (r : ℝ) (P : Kernel D) (A : Vec D → Vec D) : ℕ → Block D → ℝ
  | 0 => 0
  | n+1 => update r (A (projected P A n))

theorem iterates (a : Subcritical r p) (legal : Excludes Q) (ha : Admissible Q p A)
    (hp : Lowering P (tensor (T D r))) (n : ℕ) :
    Invariant n r (sourceAt r P A n) (projected P A n) ∧ U (projected P A n) < 1 := by
  suffices h : Invariant n r (sourceAt r P A n) (projected P A n) from ⟨h,h.strict a⟩
  induction n with
  | zero => exact initial_state D r
  | succ n ih =>
    obtain ⟨nonneg,bound⟩ := ha _ ih.projected_nonneg (ih.strict a)
    have s := next_state a legal ih nonneg bound
    have e := lower_moment hp nonneg le_rfl
    exact ⟨s.source_nonneg,fun J => (e J).1,s.major,fun J => (e J).2⟩

/-- Uniform over true alphabets, tests, lower weights, kernels, radii and heights. -/
def Family (p : ℝ) : Prop :=
  ∀ (D : Library) (Q : Test D), Excludes Q → ∀ r : ℝ, 0 < r → r < p →
    ∀ A : Vec D → Vec D, Admissible Q p A →
    ∀ P : Kernel D, Lowering P (tensor (T D r)) → ∀ n,
      Invariant n r (sourceAt r P A n) (projected P A n) ∧ U (projected P A n) < 1

theorem family (small : p < 1) (rate : Growth1324.Forest.Strip.L ≤ 1 / p^2) : Family p :=
  fun _ _ legal _ pos lt _ ha _ hp n => iterates ⟨pos,lt,small,rate⟩ legal ha hp n

theorem projected_eq (P : Kernel D) (A : Vec D → Vec D) (n : ℕ) :
    projected P A n = (fun v => applyKernel P (A v))^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [projected, Function.iterate_succ_apply', ih]

theorem full_iterates (a : Subcritical r p) (legal : Excludes Q) (ha : Admissible Q p A)
    (n : ℕ) :
    Invariant n r (sourceAt r (tensor (T D r)) A n) ((fullMap r A)^[n] 0) ∧
    U ((fullMap r A)^[n] 0) < 1 := by
  have h := iterates a legal ha (exact_lower D a.pos (a.lt.trans a.small)).product n
  rw [projected_eq] at h
  exact h

theorem cut_iterates (a : Subcritical r p) (legal : Excludes Q) (ha : Admissible Q p A)
    {K : D.shape → D.shape → ℝ} (hk : Lowering K (T D r)) (n : ℕ) :
    Invariant n r (sourceAt r (restricted D.order K D.m) A n) ((cutMap K A)^[n] 0) ∧
    U ((cutMap K A)^[n] 0) < 1 := by
  have h := iterates a legal ha (hk.cut D.order D.m) n
  rw [projected_eq] at h
  exact h

end
end Growth1324.Lower.AlignedTransfer

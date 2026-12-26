import Growth1324.Upper.Prices.Letters.LowerEstimate

open Contour StanleyWilf RootCut Scan RootBinding Charge
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace Walk

def leaf := Forest.node .nil .nil

/-- Primitive obligations on one common set of data. -/
structure Input where
  n : ℕ
  e : Site ≃ Fin n
  b : Bias
  α : ℚ
  y : ℚ
  H : Graph.Word → ℚ
  g : Stack → ℚ
  d : Tables
  p : Plan
  T : Data n
  strict : Bool
  ha : 0 < α
  hb : α ≤ 1
  t : Tests b H g y
  pay : Payments e b α d T.out T.tag H
  copies : Copies p T
  ok : Local e b α d p T
  keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true
  starts : seeds d p = true
  spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12
    (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true

def x (a y : ℚ) : ℝ := (a : ℝ) * (1 - (a : ℝ)) * (y : ℝ)

def V (H : Graph.Word → ℚ) (f : Forest) :=
  RootStep.price (rate (height H)) f.mirror

def normPrice (a : ℚ) (H : Graph.Word → ℚ) (f : Forest) :=
  V H f / (a : ℝ) ^ vertices f

theorem finiteSmall (N : ℕ) : {u : Forest | 0 < vertices u ∧ vertices u ≤ N}.Finite := by
  let W := {w : List Bool // w.length ≤ N + N}
  let _ : Finite W := List.finite_length_le Bool _
  let encode : {u : Forest // 0 < vertices u ∧ vertices u ≤ N} → W :=
    fun u => ⟨u.val.path,by
      rw [maskLength,closes]
      exact Nat.add_le_add u.property.2 u.property.2⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective encode ?_
  intro u v h
  have e : u.val.path = v.val.path := congrArg Subtype.val h
  exact Subtype.ext (by simpa using congrArg Forest.parse e)

def outputs (N : ℕ) := (finiteSmall N).toFinset

theorem mem (N : ℕ) (u : Forest) :
    u ∈ outputs N ↔ 0 < vertices u ∧ vertices u ≤ N := by
  exact Set.Finite.mem_toFinset _

def op (z : ℝ) (N : ℕ) (v : Forest → ℝ) (f : Forest) :=
  ∑ u ∈ outputs N, (multiplicity f u : ℝ) * (z ^ vertices u * v u)

theorem rescale {a : ℚ} (ha : 0 < a) (y : ℚ) (H : Graph.Word → ℚ) (u : Forest) :
    x a y ^ vertices u * normPrice a H u =
    ((1 - (a : ℝ)) * y)^vertices u * V H u := by
  have h : (a : ℝ) ^ vertices u ≠ 0 := (pow_pos (Rat.cast_pos.mpr ha) _).ne'
  rw [x,mul_assoc,mul_pow,normPrice,mul_comm ((a : ℝ)^_),mul_assoc,
    mul_div_cancel₀ _ h]

theorem splitEmpty (z : ℝ) (N : ℕ) (v : Forest → ℝ) (f : Forest) :
    (∑ u ∈ insert Forest.nil (outputs N), (multiplicity f u : ℝ) *
      (z ^ vertices u * v u)) = v .nil + op z N v f := by
  have h : Forest.nil ∉ outputs N := fun h => (lt_irrefl 0) ((mem _ _).mp h).1
  rw [Finset.sum_insert h,emptyUnique,Nat.cast_one,one_mul,
    show vertices .nil = 0 from rfl,pow_zero,one_mul]
  rfl

variable (D : Input)

theorem x_nonneg : 0 ≤ x D.α D.y := by
  have h : (D.α : ℝ) ≤ 1 := by exact_mod_cast D.hb
  exact mul_nonneg (mul_nonneg (Rat.cast_pos.mpr D.ha).le (sub_nonneg.mpr h))
    (Rat.cast_pos.mpr D.t.positive).le

theorem positive (f : Forest) : 0 < normPrice D.α D.H f := by
  have hp : Prices (height D.H) := fun _ hw => Rat.cast_pos.mpr (D.pay.pos _ hw)
  exact div_pos (pricePos hp _) (pow_pos (Rat.cast_pos.mpr D.ha) _)

theorem initial : normPrice D.α D.H leaf = 1 / (D.α : ℝ) := by
  have hp : Prices (height D.H) := fun _ hw => Rat.cast_pos.mpr (D.pay.pos _ hw)
  have hu : height D.H [] = 1 := by
    change (D.H [] : ℝ) = 1
    rw [D.pay.unit,Rat.cast_one]
  change RootStep.price (rate (height D.H)) leaf / (D.α : ℝ)^1 = _
  rw [leaf,(normalized hp hu).2.2,pow_one]
/-- For any input D and cutoff N, the normalized price dominates one plus its weighted sum over nonempty outputs at every forest. -/
theorem supersolution (N : ℕ) (f : Forest) :
    1 + op (x D.α D.y) N (normPrice D.α D.H) f ≤ normPrice D.α D.H f := by
  have h := finiteFillings D.e D.b D.ha D.hb D.t D.pay D.copies D.ok D.keys
    D.starts D.spans f (insert Forest.nil (outputs N))
  have h0 : normPrice D.α D.H .nil = 1 := by
    simp [normPrice,V,vertices,Forest.path,Forest.mirror,RootStep.price]
  rw [← h0,← splitEmpty]
  apply (le_div_iff₀
    (pow_pos (Rat.cast_pos.mpr D.ha) _)).mpr
  rw [mul_comm]
  simp_rw [rescale D.ha]
  exact h

end Walk

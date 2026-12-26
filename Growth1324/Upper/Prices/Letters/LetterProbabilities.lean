import Growth1324.Upper.Prices.Letters.LetterRows

open Contour StanleyWilf RootCut Scan RootBinding
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace Charge

def term (α y : ℚ) (H : Graph.Word → ℚ) (f g : Forest) :=
  (α : ℝ)^vertices f * (((1-(α : ℝ)) * y)^vertices g *
    RootStep.price (rate (height H)) g.mirror)

def mass (α y : ℚ) (H : Graph.Word → ℚ) (f : Forest) (x : Bounds.Inputs f) :=
  term α y H f x.val.second

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α y : ℚ} {H : Graph.Word → ℚ}
  {g : Stack → ℚ} {d : Tables} {p : Plan} {T : Data n}
  (ha : 0 < α) (hb : α ≤ 1) (t : Tests b H g y)

theorem emptyTerm (α y : ℚ) (H : Graph.Word → ℚ) (f : Forest) :
    term α y H f .nil = (α : ℝ)^vertices f := by
  simp [term,vertices,Forest.path,Forest.mirror,RootStep.price]

theorem firstEmpty (x : Bounds.Inputs .nil) :
    x.val.second = .nil ∧ x.val.mask = [] ∧ SourceOrder.run x.val = [] := by
  obtain ⟨a,b,m⟩ := (GapOrder.byVertices _ _ _).mp x.val.order
  rw [x.property] at a
  change x.val.mask.count true = 0 at a
  have z : x.val.mask = [] := by
    rcases m with z | z
    · exact z
    obtain ⟨p,k⟩ := List.getLast?_eq_some_iff.mp z
    simp [k] at a
  rw [z,closes,reflected] at b
  have q : x.val.second = .nil := by
    cases u : x.val.second with
    | nil => rfl
    | node c d => rw [u,countNode] at b; contradiction
  refine ⟨q,z,?_⟩
  rw [SourceOrder.run,z,q,x.property]
  rfl

include ha hb t

theorem fromTests (hp : Prices (height H)) (one : height H [] = 1)
    (f : Forest) (x : Bounds.Inputs f) :
    mass α y H f x ≤ (probability e b α (SourceOrder.run x.val) (e Contour.start) : ℝ) := by
  have w := lower e (Charge.rows hp one t) ha.le hb f x
  rw [div_mul_cancel₀ _ (cPos b).ne'] at w
  exact w

theorem massNonneg (hp : Prices (height H)) (f : Forest) (x : Bounds.Inputs f) :
    0 ≤ mass α y H f x := by
  have a : (0 : ℝ) < α := Rat.cast_pos.mpr ha
  have z : (α : ℝ) ≤ 1 := by exact_mod_cast hb
  exact mul_nonneg (pow_nonneg a.le _) (mul_nonneg (pow_nonneg
    (mul_nonneg (sub_nonneg.mpr z) (Rat.cast_pos.mpr t.positive).le) _) (pricePos hp _).le)

variable (pay : Payments e b α d T.out T.tag H)

include pay

theorem original (f : Forest) (x : Bounds.Inputs f) :
    mass α y H f x ≤ (probability e b α (SourceOrder.run x.val) (e Contour.start) : ℝ) := by
  apply fromTests e b ha hb t _ _ f x
  · exact fun w hw => Rat.cast_pos.mpr (pay.pos _ hw)
  change (H [] : ℝ) = 1
  rw [pay.unit,Rat.cast_one]

theorem compare (f : Forest) :
    Summable (mass α y H f) ∧
    (∑' x, mass α y H f x) ≤
      ∑' x : Bounds.Inputs f, (probability e b α (SourceOrder.run x.val) (e Contour.start) : ℝ) := by
  have s := (Bounds.sources e b ha hb f (e Contour.start) 7 (.inr rfl)).1
  have le := original e b ha hb t pay f
  have hp : Prices (height H) := fun _ hw => Rat.cast_pos.mpr (pay.pos _ hw)
  have r := Summable.of_nonneg_of_le (massNonneg b ha hb t hp f) le s
  exact ⟨r,r.tsum_le_tsum le s⟩

variable {strict : Bool} (copies : Copies p T) (ok : Local e b α d p T)
    (keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true)
    (starts : seeds d p = true)
    (spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12
      (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true)

include copies ok keys starts spans

theorem weighted (f : Forest) :
    Summable (mass α y H f) ∧
    (∑' x, mass α y H f x) ≤ RootStep.price (rate (height H)) f.mirror := by
  obtain ⟨s,u⟩ := compare e b ha hb t pay f
  exact ⟨s,u.trans (RootBinding.fromShards e b ha hb copies ok keys starts spans pay f
    (e Contour.start))⟩

end Charge

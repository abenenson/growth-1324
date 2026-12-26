import Growth1324.Upper.Prices.Letters.LetterProbabilities

open Contour StanleyWilf RootCut Scan RootBinding Placement
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace Charge

abbrev Fiber (f u : Forest) := {x : Bounds.Inputs f // x.val.second = u}

def multiplicity (f u : Forest) := Nat.card (Fiber f u)

theorem maskLength (w : Word) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp <;> omega

theorem dimensions {f u : Forest} (x : Fiber f u) :
    x.val.val.mask.count true = vertices f ∧ x.val.val.mask.count false = vertices u := by
  obtain ⟨a,b,_⟩ := (GapOrder.byVertices _ _ _).mp x.val.val.order
  rw [x.val.property] at a
  rw [x.property,closes,reflected] at b
  exact ⟨a.trans (reflected _),b⟩

theorem determined {f u : Forest} {x z : Fiber f u}
    (m : x.val.val.mask = z.val.val.mask) : x = z := by
  obtain ⟨⟨⟨f₁,u₁,w,_,_⟩,rfl⟩,rfl⟩ := x
  obtain ⟨⟨⟨f₂,u₂,z,_,_⟩,a⟩,b⟩ := z
  change f₂ = f₁ at a
  change u₂ = u₁ at b
  change w = z at m
  cases a
  cases b
  cases m
  rfl

theorem finiteFiber (f u : Forest) : Finite (Fiber f u) := by
  let U := {w : Word // w.length ≤ vertices f + vertices u}
  let _ : Finite U := List.finite_length_le Bool _
  let m : Fiber f u → U := fun x => ⟨x.val.val.mask,by
    rw [maskLength,(dimensions x).1,(dimensions x).2]⟩
  exact Finite.of_injective m fun _ _ eq => determined (congrArg Subtype.val eq)

def emptyOutput (f : Forest) : Fiber f .nil := by
  refine ⟨⟨⟨f,.nil,List.replicate (vertices f) true,?_,?_⟩,rfl⟩,rfl⟩
  · apply (GapOrder.byVertices _ _ _).mpr
    rw [List.count_replicate_self,closes,reflected]
    refine ⟨(reflected _).symm,by simp [List.count_replicate,vertices,Forest.path],?_⟩
    cases vertices f with
    | zero => exact .inl rfl
    | succ n => exact .inr (by simp [List.replicate_succ'])
  rintro ⟨p,l,b,r,q,eq,_⟩
  have h := congrArg (List.count false) eq
  simp [List.count_replicate] at h

theorem emptyUnique (f : Forest) : multiplicity f .nil = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨emptyOutput f,fun x => determined ?_⟩
  obtain ⟨a,b⟩ := dimensions x
  change x.val.val.mask = List.replicate (vertices f) true
  rw [← a]
  exact (List.replicate_count_eq_of_count_eq_length (by
    rw [maskLength,b]; rfl)).symm

theorem regroup {α y : ℚ} {H : Graph.Word → ℚ} {f : Forest}
    (s : Summable (mass α y H f)) :
    HasSum (fun u => (multiplicity f u : ℝ) * term α y H f u)
      (∑' x, mass α y H f x) := by
  refine (s.hasSum.tsum_fiberwise (fun x => x.val.second)).congr_fun ?_
  intro u
  symm
  change (∑' x : Fiber f u, mass α y H f x.val) = _
  have k : (fun x : Fiber f u => mass α y H f x.val) = fun _ => term α y H f u := by
    funext x
    rw [mass,x.property]
  rw [k,tsum_const,nsmul_eq_mul]
  rfl

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) {α y : ℚ} {H : Graph.Word → ℚ}
  {g : Stack → ℚ} {d : Tables} {p : Plan} {T : Data n}
  (ha : 0 < α) (hb : α ≤ 1) (t : Tests b H g y)
  (pay : Payments e b α d T.out T.tag H)
  {strict : Bool} (copies : Copies p T) (ok : Local e b α d p T)
  (keys : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true)
  (starts : seeds d p = true)
  (spans : ∀ j, j < 96 → checkRange (blockOK d p strict) 12
    (Graph.Binding.Mask.start j) (Graph.Binding.Mask.count j) = true)

include ha hb t pay copies ok keys starts spans

theorem fillings (f : Forest) :
    Summable (fun u => (multiplicity f u : ℝ) * term α y H f u) ∧
    (∑' u, (multiplicity f u : ℝ) * term α y H f u) ≤
      RootStep.price (rate (height H)) f.mirror := by
  obtain ⟨s,u⟩ := weighted e b ha hb t pay copies ok keys starts spans f
  have w := regroup s
  exact ⟨w.summable,w.tsum_eq.trans_le u⟩
/-- Under the table hypotheses, the weighted sum over any finite set of outputs, including multiplicities and the input factor, is bounded by the mirrored input price. -/
theorem finiteFillings (f : Forest) (a : Finset Forest) :
    (α : ℝ)^vertices f * (∑ u ∈ a, (multiplicity f u : ℝ) *
      (((1-(α : ℝ))*y)^vertices u * RootStep.price (rate (height H)) u.mirror)) ≤
      RootStep.price (rate (height H)) f.mirror := by
  obtain ⟨s,u⟩ := fillings e b ha hb t pay copies ok keys starts spans f
  have hp : Prices (height H) := fun _ hw => Rat.cast_pos.mpr (pay.pos _ hw)
  have z : (α : ℝ) ≤ 1 := by exact_mod_cast hb
  have pos (w : Forest) : 0 ≤ term α y H f w :=
    mul_nonneg (pow_nonneg (Rat.cast_pos.mpr ha).le _) (mul_nonneg (pow_nonneg
      (mul_nonneg (sub_nonneg.mpr z) (Rat.cast_pos.mpr t.positive).le) _) (pricePos hp _).le)
  refine le_trans (le_of_eq ?_) ((s.sum_le_tsum a
    (fun w _ => mul_nonneg (Nat.cast_nonneg _) (pos w))).trans u)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact mul_left_comm _ _ _

end Charge

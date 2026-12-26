import Growth1324.Upper.Layers.CommonAnchors

section

open StanleyWilf Walk Charge RootBinding RootCut
open scoped Classical
noncomputable section
namespace WalkTests

theorem growthClient (cover : Coverage) (D : Input)
    (h : (1 - (D.α : ℝ)) * D.y < 1)
    (e : (D.α : ℝ) * (1 - D.α) * D.y = 1000 / 11999) : Bound 12 := by
  apply fromCoverage cover D _ e
  have a : (0 : ℝ) < D.α := Rat.cast_pos.mpr D.ha
  rw [ratio,x,mul_assoc,mul_comm (D.α : ℝ),mul_div_cancel_right₀ _ a.ne']
  exact h

end WalkTests

end
end

section

open StanleyWilf Walk Charge RootBinding RootCut Scan Contour
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace WalkClient

theorem exact_cast (a y : ℚ) : x a y = ((a * (1-a) * y : ℚ) : ℝ) := by
  simp [x]

theorem lostFactor {a y : ℚ} (h : a < 1) (p : 0 < y) :
    x a y < (1 - (a : ℝ)) * y := by
  have u : (a : ℝ) < 1 := by exact_mod_cast h
  rw [x,mul_assoc]
  exact mul_lt_of_lt_one_left (mul_pos (sub_pos.mpr u) (Rat.cast_pos.mpr p)) u

theorem leafControl {a : ℚ} (ha : 0 < a) (hb : a < 1) :
    normPrice a (fun _ => 1) leaf = 1 / (a : ℝ) ∧
      1 < normPrice a (fun _ => 1) leaf := by
  let H : Graph.Word → ℚ := fun _ => 1
  have hp : Prices (height H) := fun _ _ => by simp [H,height]
  have h := (normalized hp (by simp [height,H])).2.2
  change RootStep.price (rate (height H)) (.node .nil .nil) / (a : ℝ)^1 = _ ∧
    1 < RootStep.price (rate (height H)) (.node .nil .nil) / (a : ℝ)^1
  rw [h,pow_one]
  exact ⟨rfl,(one_lt_div₀ (Rat.cast_pos.mpr ha)).mpr (by exact_mod_cast hb)⟩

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

theorem paths (N m : ℕ) :
    (∑ l ∈ chains N m leaf, ((α * (1-α) * y : ℚ) : ℝ) ^ (1 + (l.map Walk.cost).sum)) ≤
      ((α * (1-α) * y : ℚ) : ℝ) / α := by
  let D : Input := ⟨n,e,b,α,y,H,g,d,p,T,strict,ha,hb,t,pay,copies,ok,keys,starts,spans⟩
  rw [← exact_cast]
  exact chain_bound D N m
/-- Under the table and coverage hypotheses, the weighted count of indecomposable avoiders through size N is at most x/α. -/
theorem indecomposables (cover : ∀ a : Piece, ∃ l, Represents a.val l) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (I i : ℝ) * x α y ^ i) ≤ x α y / α := by
  let D : Input := ⟨n,e,b,α,y,H,g,d,p,T,strict,ha,hb,t,pay,copies,ok,keys,starts,spans⟩
  exact I_le (fromLayouts cover) D N
/-- The table hypotheses, coverage, (1−α)y < 1 and α(1−α)y = 1000/11999 imply Bound 12. -/
theorem conditional (cover : ∀ a : Piece, ∃ l, Represents a.val l)
    (room : (1-α)*y < 1) (eq : α*(1-α)*y = 1000/11999) : Bound 12 := by
  let D : Input := ⟨n,e,b,α,y,H,g,d,p,T,strict,ha,hb,t,pay,copies,ok,keys,starts,spans⟩
  apply WalkTests.growthClient cover D
  · change (1 - (α : ℝ)) * y < 1
    exact_mod_cast room
  change x α y = _
  rw [exact_cast,eq]
  norm_num

end WalkClient

end
end

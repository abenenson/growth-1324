import Growth1324.Upper.Layers.MaskRecovery
import Growth1324.Upper.Layers.LayerBound

open StanleyWilf Walk Charge RootBinding RootCut Scan Contour Filter Topology
open Graph.Binding Graph.Binding.Mask
noncomputable section
namespace CoverageClient

theorem actual (a : Piece) :
    ∃ l, Layout leaf l ((List.finRange a.val.1).reverse.map a.val.2.val.symm)
        (List.finRange a.val.1) ∧ Linked leaf l ∧
      1 + (l.map Walk.cost).sum = a.val.1 := by
  exact ⟨encoding.code a,legal_encoding a,encoding.legal a,encoding.size a⟩

theorem code_injective : Function.Injective (fromLayouts coverage).code := by
  exact encoding.inj

theorem bounded_depth (a : Piece) :
    encoding.code a ∈ chains a.val.1 a.val.1 leaf := by
  exact in_chains encoding le_rfl

theorem finite_bound (D : Input) (hr : ratio D < 1) (n : ℕ) :
    (Nat.card {π : Equiv.Perm (Fin n) // Avoids π} : ℝ) * x D.α D.y ^ n ≤
      (1 - x D.α D.y / D.α)⁻¹ := by
  exact count_weighted encoding D hr n

theorem limit_bound (D : Input) (hr : ratio D < 1) (hx : 0 < x D.α D.y) :
    ∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ n : ℕ, 0 < n → root n ≤ L) ∧
      L ≤ (x D.α D.y)⁻¹ := by
  exact conditional_growth D hr hx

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

theorem indecomposables (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (I i : ℝ) * x α y ^ i) ≤ x α y / α := by
  exact WalkClient.indecomposables e b ha hb t pay copies ok keys starts spans coverage N

theorem conditional (room : (1-α)*y < 1) (eq : α*(1-α)*y = 1000/11999) :
    Bound 12 := by
  exact WalkClient.conditional e b ha hb t pay copies ok keys starts spans coverage room eq

end CoverageClient

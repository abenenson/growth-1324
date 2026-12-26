import Growth1324.Upper.Check.Guards.PaymentTest

open ExactGap FreeRound RootBinding Contour Scan
open Graph.Binding Graph.Binding.Mask
namespace PayCheck

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (d : Tables) (b : Book n)

theorem checks_at {v : Vec} {w : Graph.Word} (h : rowOK e q b v w = true) (i : Fin n) :
    labelsOK b v w i = true ∧
    gapOK e q b v (transform b.free v (b.g w)) w i = true := by
  unfold rowOK at h
  simp only [Bool.and_eq_true] at h
  exact Bool.and_eq_true_iff.mp (all_sites.mp h.2.2 i)

theorem label_bound {v : Vec} {w u : Graph.Word} (h : rowOK e q b v w = true)
    (hu : Graph.Legal u) (hp : u <+: w) (i : Fin n) :
    ExactGap.val (dot v (b.φ i)) ≤ heightQ b w * tagQ b (Graph.tag u) i := by
  have tags := (Bool.and_eq_true_iff.mp h).1
  have m := (tags_exact tags (Graph.tag u)).mpr ⟨u,hu,hp,rfl⟩
  have hit := List.all_eq_true.mp (checks_at e q b h i).1 _ m
  exact label_le (of_decide_eq_true hit)

theorem free_bound {v : Vec} {w : Graph.Word} (h : rowOK e q b v w = true)
    (s : every (base b) = true) :
    let z := transform b.free v (b.g w)
    let F := fun i ↦ raw (dot z (b.φ i))
    Signed.Super alpha (G e (bias q)) (fun i ↦ ExactGap.val (dot v (b.φ i))) F ∧
      ∀ i, F i ≤ heightQ b w := by
  let z := transform b.free v (b.g w)
  let f := fun i ↦ dot z (b.φ i)
  constructor
  · apply ExactGap.super e q f (fun i ↦ dot v (b.φ i))
    exact fun i ↦ (Bool.and_eq_true_iff.mp (checks_at e q b h i).2).1
  intro i
  have hb := (Bool.and_eq_true_iff.mp (all_sites.mp s i)).1
  have hc := (Bool.and_eq_true_iff.mp (checks_at e q b h i).2).2
  exact cap_le (FreeRound.upper z _ _ hb) (of_decide_eq_true hc)

theorem empty_code : [] ∈ Graph.codes := by
  exact Graph.codes_mem.mpr (.inl ⟨rfl,rfl,by decide⟩)

theorem unit (h : check e q d b = true) : heightQ b [] = 1 := by
  have he := (Bool.and_eq_true_iff.mp (all_codes e q d b h empty_code)).2
  rw [ite_eq_left rfl,decide_eq_true_eq] at he
  rw [heightQ,he,price,div_self posU.ne']

theorem prices_pos (h : check e q d b = true) (w : Graph.Word) (hw : w ∈ Graph.codes) :
    0 < heightQ b w := by
  have hp := (Bool.and_eq_true_iff.mp (all_codes e q d b h hw)).1
  have p : 0 < b.h w := of_decide_eq_true hp
  exact div_pos (by exact_mod_cast p) posU
/-- The integer payment check implies the payment inequalities for the decoded rows and prices. -/
theorem payments (h : check e q d b = true) :
    Payments e (bias q) alpha d (outputQ b) (tagQ b) (heightQ b) := by
  have baseOK := (Bool.and_eq_true_iff.mp h).1
  refine ⟨unit e q d b h,?_,prices_pos e q d b h,?_,?_⟩
  · intro i
    exact bang_le (of_decide_eq_true (Bool.and_eq_true_iff.mp (all_sites.mp baseOK i)).2)
  · intro w hw ne u hu hp i
    obtain ⟨v,hv,eq⟩ := checked_root e q d b h hw ne
    rw [eq]
    exact label_bound e q b hv hu hp i
  intro w hw ne
  obtain ⟨v,hv,eq⟩ := checked_root e q d b h hw ne
  rw [eq]
  exact ⟨_,free_bound e q b hv baseOK⟩

end PayCheck

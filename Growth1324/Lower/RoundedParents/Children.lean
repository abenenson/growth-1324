module

public import Growth1324.Lower.RoundedParents.Factors

@[expose] public section

/-! Removing the compulsory root bit leaves a completely arbitrary mask
on the ordered child forest, including the possibility of deleting all roots. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section
variable {x : Bool} {F A D : Forest}

abbrev ChildMasks (x : Bool) (F A : Forest) :=
  {b : Bits // b.length = size F ∧ project x F b = A}

def wrap (x : Bool) (b : Bits) : Bits := if x then true :: b else b ++ [true]

theorem node_inj : Function.Injective node := by
  intro A B e
  have h := congrArg MaskedJoins.children e
  rw [node_eq, MaskedJoins.children_node, MaskedJoins.children_node] at h
  exact h

theorem wrap_inj (x : Bool) : Function.Injective (wrap x) := by
  intro b c e
  cases x
  · exact List.append_cancel_right (show b ++ [true] = c ++ [true] from e)
  · exact (List.cons.inj (show true :: b = true :: c from e)).2

theorem child_exists (p : OnePick x (node F) (node A)) :
    ∃ b : ChildMasks x F A, mask x p.val.runs = wrap x b.val := by
  obtain ⟨s,h,g⟩ := p
  cases x
  · obtain ⟨B,b,e,f,l,r⟩ := selection_Y s
    obtain rfl := node_inj (h.symm.trans e)
    exact ⟨⟨b,l,node_inj (r.symm.trans g)⟩, f⟩
  · obtain ⟨B,b,e,f,l,r⟩ := selection_X s
    obtain rfl := node_inj (h.symm.trans e)
    exact ⟨⟨b,l,node_inj (r.symm.trans g)⟩, f⟩

def child (p : OnePick x (node F) (node A)) := Classical.choose (child_exists p)

theorem child_spec (p : OnePick x (node F) (node A)) :
    mask x p.val.runs = wrap x (child p).val := Classical.choose_spec (child_exists p)

theorem selection_ext {s t : Selection} (a : s.tree = t.tree) (b : s.runs = t.runs) :
    s = t := by
  obtain ⟨f,u,h⟩ := s
  obtain ⟨g,v,k⟩ := t
  change f = g at a
  change u = v at b
  subst g v
  rfl

theorem child_bijective : Function.Bijective (child (x := x) (F := F) (A := A)) := by
  constructor
  · intro p q e
    have eq := child_spec p
    rw [e, ← child_spec q] at eq
    have runs := mask_inj x eq
    have t := p.property.1.trans q.property.1.symm
    exact Subtype.ext (selection_ext t runs)
  · intro b
    have ex : ∃ u, mask x u = wrap x b.val := by
      cases x
      · exact lasts_exists _
      · exact heads_exists _
    obtain ⟨u,e⟩ := ex
    have len : width u = half (node F) := by
      have l : (mask x u).length = width u := by
        cases x
        · exact lasts_length _
        · exact heads_length _
      rw [← l, e, half_node, wrap]
      split <;> simp [b.property.1]
    let s : Selection := ⟨node F,u,len⟩
    have hs : stat x s = node A := by
      change (project x [node F] (mask x u)).headD leaf = _
      rw [e]
      have g := b.property.2
      cases x
      · change projectY F b.val = A at g
        change (projectY [node F] (b.val ++ [true])).headD leaf = _
        rw [projectY_node b.property.1, g]
        rfl
      · change projectX F b.val = A at g
        change (projectX [node F] (true :: b.val)).headD leaf = _
        rw [projectX_node b.property.1, g]
        rfl
    let p : OnePick x (node F) (node A) := ⟨s,rfl,hs⟩
    exact ⟨p, Subtype.ext (wrap_inj x ((child_spec p).symm.trans e))⟩

def childEquiv (x : Bool) (F A : Forest) :
    OnePick x (node F) (node A) ≃ ChildMasks x F A :=
  Equiv.ofBijective _ child_bijective

def jointEquiv (F A D : Forest) :
    OnePick true (node F) (node A) × OnePick false (node F) (node D) ≃
      ChildMasks true F A × ChildMasks false F D :=
  Equiv.prodCongr (childEquiv true F A) (childEquiv false F D)

theorem pick_count {m : ℕ} (hm : 2 ≤ m) {S : Finset Tree} (mem : node F ∈ S)
    (x : Bool) (A : Forest) :
    Nat.card (AlignedTransfer.Pick (trees hm S) x ⟨node F,mem⟩ (node A)) =
      Nat.card (ChildMasks x F A) := Nat.card_congr (childEquiv x F A)

end
end Growth1324.Lower.RoundedParents

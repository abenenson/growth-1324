module

public import Growth1324.Lower.RoundedParents.Library

@[expose] public section

/-! Exact fibers over the original and projected forests. No cap is imposed
on an internal list of marks or on an auxiliary forest. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section

variable {F I : Forest} {b : Bits} {x : Bool}

theorem decode_X (h : Roots F b) :
    ∃ l : List Selection, l.map Selection.tree = F ∧ heads (runsOf l) = b := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons A F b c hb _ ih =>
    obtain ⟨l, rfl, rfl⟩ := ih
    obtain ⟨u,e⟩ := heads_exists b
    have len : width u = half (node A) := by
      rw [← heads_length, e, List.length_cons, hb, half_node]
    refine ⟨⟨node A, u, len⟩ :: l, rfl, ?_⟩
    change heads (u ++ runsOf l) = _
    rw [heads_append, e]

theorem decode_reflected (h : Roots F b) :
    ∃ l : List Selection, l.map Selection.tree = reflect F ∧ lasts (runsOf l) = b.reverse := by
  induction h with
  | nil => exact ⟨[], reflect_nil.symm, rfl⟩
  | @cons A F b c hb _ ih =>
    obtain ⟨l, hl, cl⟩ := ih
    obtain ⟨u,e⟩ := lasts_exists b.reverse
    have len : width u = half (node (reflect A)) := by
      rw [← lasts_length, e, List.length_append, List.length_reverse, hb, half_node,
        size_reflect]; rfl
    let s : Selection := ⟨node (reflect A), u, len⟩
    refine ⟨l ++ [s], ?_, ?_⟩
    · rw [List.map_append, hl, show node A :: F = [node A] ++ F by rfl, reflect_append,
        reflect_node]
      rfl
    · have r : runsOf (l ++ [s]) = runsOf l ++ u := by simp [runsOf, s]
      rw [r, lasts_append, e, cl, List.reverse_append, List.reverse_cons]

theorem decode (h : keep x F b) :
    ∃! l : List Selection, l.map Selection.tree = F ∧ mask x (runsOf l) = b := by
  have ex : ∃ l : List Selection, l.map Selection.tree = F ∧ mask x (runsOf l) = b := by
    cases x
    · obtain ⟨l,hl,e⟩ := decode_reflected (F := reflect F) (b := b.reverse) h
      rw [reflect_twice] at hl
      rw [List.reverse_reverse] at e
      exact ⟨l,hl,e⟩
    · exact decode_X h
  obtain ⟨l,hl,e⟩ := ex
  exact ⟨l, ⟨hl,e⟩, fun _ g => marks_unique (g.1.trans hl.symm)
    (mask_inj x (g.2.trans e.symm))⟩

abbrev Picks (x : Bool) (F I : Forest) :=
  {l : List Selection // l.map Selection.tree = F ∧ l.map (stat x) = I}

abbrev Masks (x : Bool) (F I : Forest) :=
  {b : Bits // keep x F b ∧ project x F b = I}

def encode (p : Picks x F I) : Masks x F I := by
  refine ⟨mask x (runsOf p.val), ?_⟩
  obtain ⟨h,e⟩ := marks_project x p.val
  rw [p.property.1] at h e
  exact ⟨h, e.trans p.property.2⟩

theorem encode_val (p : Picks x F I) : (encode p).val = mask x (runsOf p.val) := rfl

theorem encode_bijective : Function.Bijective (encode (x := x) (F := F) (I := I)) := by
  constructor
  · intro p q e
    have h := congrArg Subtype.val e
    rw [encode_val, encode_val] at h
    exact Subtype.ext (marks_unique (p.property.1.trans q.property.1.symm) (mask_inj x h))
  · intro b
    obtain ⟨l, ⟨hl, e⟩, _⟩ := decode b.property.1
    have g := (marks_project x l).2
    rw [hl, e, b.property.2] at g
    exact ⟨⟨l,hl,g.symm⟩, Subtype.ext ((encode_val _).trans e)⟩

def maskEquiv (x : Bool) (F I : Forest) : Picks x F I ≃ Masks x F I :=
  Equiv.ofBijective _ encode_bijective

variable {m : ℕ} {hm : 2 ≤ m} {S : Finset Tree}

def readingEquiv (x : Bool) (W : Block (trees hm S)) (J : Index (trees hm S)) :
    Fiber (fun r : Over x W => r.val.index) J ≃ Picks x W.val J.val where
  toFun r := ⟨r.val.val.marks, r.val.val.trees.trans (congrArg Subtype.val r.val.property),
    r.val.val.stats.trans (congrArg Subtype.val r.property)⟩
  invFun p := ⟨⟨⟨p.val,W,J,p.property.1,p.property.2⟩,rfl⟩,rfl⟩
  left_inv _ := Subtype.ext (Subtype.ext (Reading.unique rfl))
  right_inv _ := rfl

theorem number_masks (x : Bool) (W : Block (trees hm S)) (J : Index (trees hm S)) :
    N x W J = Nat.card (Masks x W.val J.val) :=
  Nat.card_congr ((readingEquiv x W J).trans (maskEquiv x W.val J.val))

end
end Growth1324.Lower.RoundedParents

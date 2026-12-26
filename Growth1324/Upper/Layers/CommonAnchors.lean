import Growth1324.Upper.Layers.Layout

open StanleyWilf OrderDual
namespace Walk

variable {n : ℕ} (p : Av n)

/-- A common earlier, smaller point forbids 213 in a position-ordered layer. -/
theorem upper_layer (u : List (Fin n)) (a : Fin n)
    (ha : ∀ i ∈ u, a < i ∧ p.val a < p.val i) : NoValley p.val u := by
  intro i hi j hj k _ ij jk ji ik
  exact p.property a i j k (ha i hi).1 ij jk (ha j hj).2 ji ik

theorem upper_tracks (u : List (Fin n)) (a : Fin n)
    (ha : ∀ i ∈ u, a < i ∧ p.val a < p.val i) (hu : u.Pairwise (· < ·)) :
    ∃ f : Forest, ∃ v : List (Fin n), Tracks f.mirror u v.reverse ∧
      v.Pairwise (fun i j => p.val j < p.val i) := by
  obtain ⟨f,v,t,h⟩ := traversal p.val.injective u hu (upper_layer p u a ha)
  exact ⟨f.mirror,v.reverse,by simpa using t,List.pairwise_reverse.mpr h⟩

def position (v : (Fin n)ᵒᵈ) := p.val.symm (ofDual v)

def dualPosition (v : (Fin n)ᵒᵈ) := toDual (position p v)

/-- In decreasing value order a forbidden valley lifts to 132 followed by
the common larger, later point. -/
theorem lower_layer (u : List (Fin n)ᵒᵈ) (a : Fin n)
    (ha : ∀ i ∈ u, position p i < a ∧ ofDual i < p.val a) :
    NoValley (dualPosition p) u := by
  intro i hi j hj k _ ij jk ji ik
  apply p.property (position p k) (position p i) (position p j) a ik ji (ha j hj).1
  · simpa only [position,Equiv.apply_symm_apply] using
      (show ofDual k < ofDual j from jk)
  · simpa only [position,Equiv.apply_symm_apply] using
      (show ofDual j < ofDual i from ij)
  simpa only [position,Equiv.apply_symm_apply] using (ha i hi).2

theorem lower_tracks (u : List (Fin n)ᵒᵈ) (a : Fin n)
    (ha : ∀ i ∈ u, position p i < a ∧ ofDual i < p.val a)
    (hu : u.Pairwise (· < ·)) :
    ∃ f : Forest, ∃ v : List (Fin n), Tracks f.mirror (u.map (position p)) v.reverse ∧
      v.Pairwise (· < ·) := by
  have inj : Function.Injective (dualPosition p) :=
    toDual.injective.comp (p.val.symm.injective.comp ofDual.injective)
  obtain ⟨f,v,t,h⟩ := traversal inj u hu (lower_layer p u a ha)
  refine ⟨f.mirror,(v.map (position p)).reverse,by simpa using t.map (position p),?_⟩
  exact List.pairwise_reverse.mpr (List.pairwise_map.mpr h)

end Walk

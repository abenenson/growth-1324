module

public import Growth1324.Lower.RoundedParents.Choices

@[expose] public section

/-! Multiplicities factor on aligned trees. A singleton statistic forces
one run, so the proof of uniqueness uses only the composition of the order. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section
variable {x : Bool} {F I : Forest} {t a : Tree}

abbrev OnePick (x : Bool) (t a : Tree) :=
  {s : Selection // s.tree = t ∧ stat x s = a}

def prepend (p : OnePick x t a × Picks x F I) : Picks x (t :: F) (a :: I) :=
  ⟨p.1.val :: p.2.val, congrArg₂ List.cons p.1.property.1 p.2.property.1,
    congrArg₂ List.cons p.1.property.2 p.2.property.2⟩

theorem prepend_bijective :
    Function.Bijective (prepend (x := x) (t := t) (a := a) (F := F) (I := I)) := by
  constructor
  · intro p q e
    obtain ⟨h,g⟩ := List.cons.inj (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext h) (Subtype.ext g)
  · rintro ⟨l,h,g⟩
    cases l with
    | nil => contradiction
    | cons s l =>
      obtain ⟨ht,hf⟩ := List.cons.inj h
      obtain ⟨ha,hi⟩ := List.cons.inj g
      exact ⟨(⟨s,ht,ha⟩, ⟨l,hf,hi⟩), rfl⟩

theorem count_cons (x : Bool) (t a : Tree) (F I : Forest) :
    Nat.card (Picks x (t :: F) (a :: I)) =
      Nat.card (OnePick x t a) * Nat.card (Picks x F I) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective prepend prepend_bijective)).symm

theorem count_empty (x : Bool) : Nat.card (Picks x [] []) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨[],rfl,rfl⟩, ?_⟩
  rintro ⟨l,h,_⟩
  exact Subtype.ext (List.map_eq_nil_iff.mp h)

theorem count_mismatch (x : Bool) (h : F.length ≠ I.length) :
    Nat.card (Picks x F I) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun p => h ?_⟩
  obtain ⟨l,rfl,rfl⟩ := p
  rw [List.length_map, List.length_map]

theorem count_root (x : Bool) (t : Tree) : Nat.card (OnePick x t leaf) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨root t,rfl,stat_root x t⟩, ?_⟩
  rintro ⟨s,h,e⟩
  have len := stat_half x s
  rw [e] at len
  exact Subtype.ext ((s.eq_root len.symm).trans (congrArg root h))

theorem count_roots (x : Bool) (F : Forest) :
    Nat.card (Picks x F (List.replicate F.length leaf)) = 1 := by
  induction F with
  | nil => exact count_empty x
  | cons t F ih =>
    rw [List.length_cons, List.replicate_succ, count_cons, count_root, ih, one_mul]

variable {m : ℕ} {hm : 2 ≤ m} {S : Finset Tree}

theorem count_readings (x : Bool) (W : Block (trees hm S)) (J : Index (trees hm S)) :
    N x W J = Nat.card (Picks x W.val J.val) :=
  Nat.card_congr (readingEquiv x W J)

theorem root_number (W : Block (trees hm S)) : N false W (flat (flatNo W)) = 1 := by
  rw [count_readings]
  change Nat.card (Picks false W.val (List.replicate ((flatNo W).val+1) leaf)) = 1
  rw [flatNo_length, count_roots]

theorem unique_roots (W : Block (trees hm S)) :
    ∃! r : Reading (trees hm S) false, r.block = W ∧ r.index = flat (flatNo W) := by
  obtain ⟨p,hp⟩ := Nat.card_eq_one_iff_exists.mp (root_number W)
  refine ⟨p.val.val, ⟨p.val.property,p.property⟩, ?_⟩
  rintro r ⟨e,g⟩
  exact congrArg (fun y : Fiber (fun z : Over false W => z.val.index) (flat (flatNo W)) =>
    y.val.val) (hp ⟨⟨r,e⟩,g⟩)

end
end Growth1324.Lower.RoundedParents

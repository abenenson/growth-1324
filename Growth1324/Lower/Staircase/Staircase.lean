module

public import Growth1324.Lower.Staircase.ExposedShuffle

/-! # Staircase injection

Use increasing positions and *decreasing* values. In these coordinates
the forbidden pattern is 4231 and is invariant under transposition.
The exposed cell avoids 312. The two-two case is the only restriction
on a new shuffle, as in the staircase of Bevan, Brignall, Elvey Price and Pantone.
-/
@[expose] public section
namespace Domino
noncomputable section
open Shuffle
variable {m n k : ℕ}

/-- Avoidance with values numbered downwards. -/
def Safe (q : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → q d < q b → q b < q c → q c < q a → False

/-- No 312 triple in the exposed prefix. -/
def Clean (q : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ a b c, a < b → b < c → c.val < k → q b < q c → q c < q a → False

/-- A decreasing cell in ordinary coordinates. -/
def Straight (q : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i j, i < j → j.val < k → q i < q j

/-- Forbid a red-blue-red-blue alternation of the two inversions in merged order. -/
def LegalShuffle (s : Shuffle m n k) (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :=
  ∀ (a b : Fin m) (i j : Fin n), a < b → q i < q j →
    s.red j < s.blue (p b) → s.blue (p b) < s.red i → s.red i < s.blue (p a) → False

private theorem split (i : Fin (m+n)) :
    (∃ a : Fin m, i = Fin.castAdd n a) ∨ (∃ b : Fin n, i = Fin.natAdd m b) := by
  by_cases h : i.val < m
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  exact .inr ⟨⟨i.val-m,by omega⟩, Fin.ext (by simp; omega)⟩

variable (s : Shuffle m n k) (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))

/-- The shuffle restriction suffices regardless of the number of earlier cells. -/
theorem safe_merge (h : k ≤ n) (hp : Clean p m) (hq : Clean q k) (hs : Safe q)
    (ha : LegalShuffle s p q) : Safe (s.merge p q) := by
  intro a b c d ab bc cd db bv ca
  rcases split a with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases split b with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases split c with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;>
    rcases split d with ⟨d,rfl⟩ | ⟨d,rfl⟩ <;>
    simp only [left, right, OrderEmbedding.lt_iff_lt] at db bv ca <;>
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at ab bc cd <;> try omega
  · exact hp a b c (by omega) (by omega) c.isLt bv ca
  · exact hp a b c (by omega) (by omega) c.isLt bv ca
  · exact ha a b (q.symm c) (q.symm d) (by omega) (by simp; omega) db bv ca
  · exact hq (q.symm d) (q.symm b) (q.symm c) db bv (s.exposed h ca)
      (by simp; omega) (by simp; omega)
  · exact hs (q.symm d) (q.symm b) (q.symm c) (q.symm a) db bv ca
      (by simp; omega) (by simp; omega) (by simp; omega)

theorem free_merge (h : k ≤ n) (hs : Straight p m ∨ Straight q k) :
    LegalShuffle s p q := by
  intro a b i j ab ij jb bi ia
  rcases hs with hp | hq
  · exact (s.blue.strictMono (hp a b ab b.isLt)).asymm (bi.trans ia)
  · exact ij.asymm (hq j i (s.red.lt_iff_lt.mp (jb.trans bi)) (s.exposed h ia))

theorem clean_merge (hp : Clean p m) : Clean (s.merge p q) m := by
  intro a b c ab bc hc bv ca
  rcases split a with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases split b with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases split c with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;>
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at ab bc hc <;> try omega
  simp only [left, OrderEmbedding.lt_iff_lt] at bv ca
  exact hp a b c (by omega) (by omega) c.isLt bv ca

theorem straight_merge (hp : Straight p m) : Straight (s.merge p q) m := by
  intro i j ij hj
  rcases split i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases split j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at ij hj <;> try omega
  rw [left, left]
  exact s.blue.strictMono (hp i j (by omega) j.isLt)

/-- A family with a prescribed exposed cell size, optionally decreasing. -/
abbrev Grid (n k : ℕ) (b : Bool) :=
  {q : Equiv.Perm (Fin n) // Safe q ∧ Clean q k ∧ (b = true → Straight q k)}

/-- A permitted new cell. -/
abbrev Cell (m : ℕ) (b : Bool) :=
  {p : Equiv.Perm (Fin m) // Clean p m ∧ (b = true → Straight p m)}

attribute [local instance] fintypePerm

theorem grid_le (b : Bool) : Nat.card (Grid n k b) ≤ avCount n := by
  rw [avCount, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective (fun q : Grid n k b ↦
    (⟨q.val.trans Fin.revPerm, by
      intro i j l r ij jl lr il lj jr
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at il lj jr
      exact q.property.1 i j l r ij jl lr jr lj il⟩ : Av n))
  intro x y e
  have h := congrArg Subtype.val e
  exact Subtype.ext (Equiv.ext fun i ↦ Fin.revPerm.injective
    (congrArg (fun p : Equiv.Perm (Fin n) ↦ p i) h))

/-- One transfer with every shuffle allowed. -/
theorem transfer (h : k ≤ n) (b : Bool) :
    (m+k).choose m * Nat.card (Cell m b) * Nat.card (Grid n k (!b)) ≤
      Nat.card (Grid (m+n) m b) := by
  rw [← shuffle_card h, ← Nat.card_eq_fintype_card, ← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective
    (fun x : (Shuffle m n k × Cell m b) × Grid n k (!b) ↦
      (⟨x.1.1.merge x.1.2.val x.2.val,
        safe_merge _ _ _ h x.1.2.property.1 x.2.property.2.1 x.2.property.1
          (free_merge _ _ _ h (by
            cases b
            · exact .inr (x.2.property.2.2 rfl)
            · exact .inl (x.1.2.property.2 rfl))),
        clean_merge _ _ _ x.1.2.property.1,
        fun hb ↦ straight_merge _ _ _ (x.1.2.property.2 hb)⟩ : Grid (m+n) m b))
  rintro ⟨⟨s,p⟩,q⟩ ⟨⟨t,u⟩,v⟩ e
  obtain ⟨e₁,e₂,e₃⟩ := s.unique p.val q.val (t := t) (p' := u.val) (q' := v.val)
    (congrArg Subtype.val e)
  exact Prod.ext (Prod.ext e₁ (Subtype.ext e₂)) (Subtype.ext e₃)

end
end Domino

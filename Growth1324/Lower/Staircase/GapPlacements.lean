module

public import Growth1324.Lower.Staircase.LocalShuffles

/-! # Gap placements for the joint kernel

A gap records the number of blue positions before a red vertex. The blue
prefix may have open subtrees. Only their last starting position matters.
-/
@[expose] public section
namespace Domino
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ}

abbrev Placement (m n : ℕ) := {u : Fin n → Fin (m+1) // Monotone u}

namespace Shuffle
variable (s : Shuffle m n n)

def gap : Placement m n := by
  refine ⟨fun j ↦ ⟨(univ.filter (fun i ↦ s.blue i < s.red j)).card,?_⟩,?_⟩
  · exact Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  intro i j h
  rw [Fin.le_def]
  dsimp only
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le (s.red.monotone h)⟩

theorem before (i : Fin m) (j : Fin n) :
    s.blue i < s.red j ↔ i.val < (s.gap.val j).val := by
  let a := univ.filter fun x ↦ s.blue x < s.red j
  change _ ↔ i.val < a.card
  constructor
  · intro h
    have sub : Iic i ⊆ a := fun x hx ↦ mem_filter.mpr
      ⟨mem_univ _,(s.blue.monotone (mem_Iic.mp hx)).trans_lt h⟩
    simpa [Fin.card_Iic] using card_le_card sub
  intro h
  by_contra hn
  have sub : a ⊆ Iio i := fun x hx ↦ mem_Iio.mpr (s.blue.lt_iff_lt.mp
    ((mem_filter.mp hx).2.trans_le (le_of_not_gt hn)))
  exact h.not_ge (by simpa using card_le_card sub)

theorem after (i : Fin m) (j : Fin n) :
    s.red j < s.blue i ↔ (s.gap.val j).val ≤ i.val := by
  have ne : s.blue i ≠ s.red j := fun e ↦ s.red_out j (e ▸ s.blue_mem i)
  rw [← not_lt, ← before, not_lt, le_iff_lt_or_eq]
  exact (or_iff_left ne.symm).symm

theorem red_place (j : Fin n) :
    (s.red j).val = j.val + (s.gap.val j).val := by
  let a := univ.filter fun i ↦ s.blue i < s.red j
  have e : Iio (s.red j) = (Iio j).map s.red.toEmbedding ∪ a.map s.blue.toEmbedding := by
    ext x
    constructor
    · intro hx
      rw [mem_union]
      by_cases h : x ∈ s.val
      · have hh : x ∈ univ.map s.blue.toEmbedding := by simpa [blue]
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hh
        exact .inr (mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,mem_Iio.mp hx⟩,rfl⟩)
      have hh : x ∈ univ.map s.red.toEmbedding := by simpa [red]
      obtain ⟨i,_,rfl⟩ := mem_map.mp hh
      exact .inl (mem_map.mpr ⟨i,mem_Iio.mpr (s.red.lt_iff_lt.mp (mem_Iio.mp hx)),rfl⟩)
    intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_Iio.mpr (s.red.strictMono (mem_Iio.mp hi))
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_Iio.mpr (mem_filter.mp hi).2
  have dis : Disjoint ((Iio j).map s.red.toEmbedding) (a.map s.blue.toEmbedding) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨l,_,e⟩ := mem_map.mp hy
    exact s.red_out i (e ▸ s.blue_mem l)
  rw [← Fin.card_Iio, e, card_union_of_disjoint dis, card_map, card_map, Fin.card_Iio]
  rfl

end Shuffle

namespace Placement
variable (u : Placement m n)

def pos (j : Fin n) : Fin (m+n) := ⟨j.val + (u.val j).val, by
  have := (u.val j).isLt
  omega⟩

theorem strict : StrictMono u.pos := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (u.property h.le)

def shuffle : Shuffle m n n :=
  let red := univ.image u.pos
  ⟨redᶜ,mem_powersetCard.mpr ⟨fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i.isLt⟩,by
    rw [card_compl, Fintype.card_fin]
    unfold red
    rw [card_image_of_injective _ u.strict.injective,card_univ,Fintype.card_fin]
    omega⟩⟩

theorem red_eq (j : Fin n) : u.shuffle.red j = u.pos j := by
  symm
  apply congrFun _ j
  apply orderEmbOfFin_unique _ _ u.strict
  intro i
  simp only [shuffle, compl_compl]
  exact mem_image_of_mem _ (mem_univ i)

theorem gap_shuffle : u.shuffle.gap = u := by
  apply Subtype.ext
  funext j
  have h := u.shuffle.red_place j
  rw [u.red_eq] at h
  exact Fin.ext (Nat.add_left_cancel h.symm)

end Placement

theorem Shuffle.shuffle_gap (s : Shuffle m n n) : s.gap.shuffle = s := by
  have h : s.gap.pos = s.red := funext fun i ↦ Fin.ext (s.red_place i).symm
  apply Subtype.ext
  simp only [Placement.shuffle, h, red, image_orderEmbOfFin_univ, compl_compl]

namespace Profile
variable (p : Cell m false) (q : Cell n false)

/-- The last blue ancestor still open after the first g blue vertices,
in one-based preorder coordinates. -/
def cut (g : ℕ) : ℕ :=
  univ.sup fun b ↦ if (p.val b).val < g ∧ ∃ a < b, g ≤ (p.val a).val
    then (p.val b).val + 1 else 0

theorem cut_le (g h : ℕ) :
    cut p g ≤ h ↔ ∀ a b, a < b → (p.val b).val < g → g ≤ (p.val a).val →
      (p.val b).val < h := by
  rw [cut, Finset.sup_le_iff]
  constructor
  · intro he a b ab bg ga
    simpa [bg, show ∃ a < b, g ≤ (p.val a).val from ⟨a,ab,ga⟩] using he b (mem_univ _)
  intro he b _
  split
  · rename_i h
    obtain ⟨bg,a,ab,ga⟩ := h
    exact he a b ab bg ga
  exact Nat.zero_le _

theorem bounded (g : ℕ) : cut p g ≤ g := (cut_le p g g).mpr fun _ _ _ h _ ↦ h

/-- Profile coordinate of the complete suffix at the indicated gap. -/
def width (g : ℕ) := g - cut p g

/-- Clipping a profile to a subinterval preserves all tests on retained gaps. -/
theorem clip (l g h : ℕ) (hl : l ≤ h) (hh : h ≤ g) :
    g-l-min (g-l) (width p g) ≤ h-l ↔ cut p g ≤ h := by
  unfold width
  have := bounded p g
  omega

/-- Every red ancestor must allow its descendants' gaps. -/
def Valid (u : Placement m n) : Prop :=
  ∀ i j, j < i → q.val i < q.val j → cut p (u.val i).val ≤ (u.val j).val

theorem legal_iff (s : Shuffle m n n) :
    LegalShuffle s p.val q.val ↔ Valid p q s.gap := by
  constructor
  · intro h i j ji ij
    apply (cut_le p _ _).mpr
    intro a b ab bg ga
    by_contra! bad
    exact h a b i j ab ij ((s.after _ _).mpr bad) ((s.before _ _).mpr bg)
      ((s.after _ _).mpr ga)
  intro h a b i j ab ij jb bi ia
  have ji := s.red.lt_iff_lt.mp (jb.trans bi)
  have ht := (cut_le p _ _).mp (h i j ji ij) a b ab
    ((s.before _ _).mp bi) ((s.after _ _).mp ia)
  exact ht.not_ge ((s.after _ _).mp jb)

def equiv : Edge p q ≃ {u : Placement m n // Valid p q u} where
  toFun s := ⟨s.val.gap,(legal_iff p q s.val).mp s.property⟩
  invFun u := ⟨u.val.shuffle,(legal_iff p q _).mpr (by rw [u.val.gap_shuffle]; exact u.property)⟩
  left_inv s := Subtype.ext s.val.shuffle_gap
  right_inv u := Subtype.ext u.val.gap_shuffle

theorem count : multiplicity p q = Nat.card {u : Placement m n // Valid p q u} :=
  Nat.card_congr (equiv p q)

end Profile
end
end Domino

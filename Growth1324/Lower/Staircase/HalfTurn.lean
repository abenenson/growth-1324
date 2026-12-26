module

public import Growth1324.Lower.Staircase.GapPlacements
public import Mathlib.Data.Fin.Rev

/-! # Mirror symmetry of cells and shuffles

Swap preorder with postorder and reverse both. This reverses the entire
shuffle and exchanges its colors. -/
@[expose] public section
namespace Domino
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ}

def mirror (p : Cell m false) : Cell m false := by
  refine ⟨(Fin.revPerm.trans p.val.symm).trans Fin.revPerm,?_,by simp⟩
  intro i j k ij jk _ h e
  change (p.val.symm j.rev).rev < (p.val.symm k.rev).rev at h
  change (p.val.symm k.rev).rev < (p.val.symm i.rev).rev at e
  apply p.property.1 _ _ _ (Fin.rev_lt_rev.mp e) (Fin.rev_lt_rev.mp h) (Fin.isLt _)
  · simpa using jk
  simpa using ij

theorem mirror_val (p : Cell m false) (j : Fin m) :
    (mirror p).val j = (p.val.symm j.rev).rev := rfl

@[simp] theorem mirror_twice (p : Cell m false) : mirror (mirror p) = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change (p.val (i.rev.rev)).rev.rev = p.val i
  simp

namespace Shuffle

def flipPos (i : Fin (m+n)) : Fin (n+m) := Fin.cast (Nat.add_comm _ _) i.rev

private theorem flip_lt {i j : Fin (m+n)} : flipPos i < flipPos j ↔ j < i :=
  Fin.rev_lt_rev

private theorem flip_flip (i : Fin (m+n)) : flipPos (flipPos i) = i := by
  apply Fin.ext
  simp only [flipPos,Fin.val_cast,Fin.val_rev]
  omega

variable (s : Shuffle m n n)

theorem flipped_mono : StrictMono (fun j : Fin n ↦ flipPos (s.red j.rev)) :=
  fun _ _ h ↦ flip_lt.mpr (s.red.strictMono (Fin.rev_lt_rev.mpr h))

def reflect (s : Shuffle m n n) : Shuffle n m m := by
  refine ⟨univ.image (fun j : Fin n ↦ flipPos (s.red j.rev)),mem_powersetCard.mpr
    ⟨fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i.isLt⟩,?_⟩⟩
  rw [card_image_of_injective _ s.flipped_mono.injective, card_univ, Fintype.card_fin]

private theorem blue_reflect (j : Fin n) :
    s.reflect.blue j = flipPos (s.red j.rev) := by
  symm
  apply congrFun _ j
  exact orderEmbOfFin_unique s.reflect.size
    (fun i ↦ mem_image_of_mem (fun j : Fin n ↦ flipPos (s.red j.rev)) (mem_univ i)) s.flipped_mono

private theorem red_reflect (j : Fin m) :
    s.reflect.red j = flipPos (s.blue j.rev) := by
  have h : StrictMono (fun i : Fin m ↦ flipPos (s.blue i.rev)) :=
    fun _ _ h ↦ flip_lt.mpr (s.blue.strictMono (Fin.rev_lt_rev.mpr h))
  symm
  apply congrFun _ j
  apply orderEmbOfFin_unique s.reflect.rest _ h
  intro i
  apply mem_compl.mpr
  intro hi
  obtain ⟨l,_,e⟩ := mem_image.mp hi
  change flipPos (s.red l.rev) = flipPos (s.blue i.rev) at e
  have he := congrArg flipPos e
  rw [flip_flip,flip_flip] at he
  exact s.red_out _ (he.symm ▸ s.blue_mem _)

theorem reflect_twice : s.reflect.reflect = s := by
  have h : ⇑s.reflect.reflect.blue = s.blue := by
    funext i
    rw [blue_reflect,red_reflect,Fin.rev_rev,flip_flip]
  have e := congrArg (fun f ↦ univ.image f) h
  exact Subtype.ext (by simpa [blue] using e)

theorem legal_reflect (p : Cell m false) (q : Cell n false)
    (h : LegalShuffle s p.val q.val) : LegalShuffle s.reflect (mirror q).val (mirror p).val := by
  intro a b i j ab ij jb bi ia
  simp only [mirror_val,Fin.rev_lt_rev] at ij
  simp only [mirror_val,red_reflect,blue_reflect,Fin.rev_rev,flip_lt] at jb bi ia
  apply h (p.val.symm j.rev) (p.val.symm i.rev) (q.val.symm b.rev) (q.val.symm a.rev) ij
  · simpa using ab
  · simpa using ia
  · simpa using bi
  simpa using jb

end Shuffle

theorem mirror_count (p : Cell m false) (q : Cell n false) :
    multiplicity p q = multiplicity (mirror q) (mirror p) := by
  have le {i j : ℕ} (x : Cell i false) (y : Cell j false) :
      multiplicity x y ≤ multiplicity (mirror y) (mirror x) := by
    refine Nat.card_le_card_of_injective
      (fun s : Edge x y ↦ (⟨s.val.reflect,s.val.legal_reflect x y s.property⟩ :
        Edge (mirror y) (mirror x))) ?_
    intro s t e
    apply Subtype.ext
    have he : s.val.reflect = t.val.reflect := congrArg Subtype.val e
    simpa only [Shuffle.reflect_twice] using congrArg Shuffle.reflect he
  exact le_antisymm (le p q) (by simpa using le (mirror q) (mirror p))

end
end Domino

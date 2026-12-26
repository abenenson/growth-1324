module

public import Growth1324.Lower.Law.DivergentSums

/-! # Local shuffles and exposed shapes

Only the relative order of the exposed prefix affects a new insertion.
A two-cell shuffle extends uniquely with all later red vertices left in place.
-/
@[expose] public section
namespace Domino
open Finset
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm
variable {m n k : ℕ}

namespace Shuffle
variable (h : k ≤ n) (s : Shuffle m k k)

/-- Extend a two-cell shuffle by the untouched tail. -/
def extend : Shuffle m n k :=
  ⟨s.val.map (Fin.castLEEmb (Nat.add_le_add_left h m)), mem_powersetCard.mpr
    ⟨by
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,a.isLt⟩,
      by rw [card_map, size]⟩⟩

theorem extend_blue (i : Fin m) :
    (extend h s).blue i = Fin.castLE (Nat.add_le_add_left h m) (s.blue i) := by
  let f := Fin.castLE (Nat.add_le_add_left h m) ∘ s.blue
  have em : ∀ a, f a ∈ (extend h s).val :=
    fun a ↦ mem_map.mpr ⟨_,s.blue_mem a,rfl⟩
  exact (congrFun (orderEmbOfFin_unique (extend h s).size em
    ((Fin.strictMono_castLE _).comp s.blue.strictMono)) i).symm

theorem extend_red (i : Fin k) :
    (extend h s).red (Fin.castLE h i) = Fin.castLE (Nat.add_le_add_left h m) (s.red i) := by
  let f (j : Fin n) : Fin (m+n) :=
    if hj : j.val < k then Fin.castLE (Nat.add_le_add_left h m) (s.red ⟨j,hj⟩)
    else Fin.natAdd m j
  have em : ∀ a, f a ∈ (extend h s).valᶜ := by
    intro a
    apply mem_compl.mpr
    intro ha
    obtain ⟨b,hb,he⟩ := mem_map.mp ha
    change Fin.castLE (Nat.add_le_add_left h m) b = f a at he
    unfold f at he
    split at he
    · exact s.red_out _ (Fin.castLE_injective _ he ▸ hb)
    · have e := congrArg Fin.val he
      simp only [Fin.val_castLE, Fin.val_natAdd] at e
      omega
  have mono : StrictMono f := by
    intro a b ab
    unfold f
    split_ifs with ha hb hc
    · apply Fin.strictMono_castLE
      exact s.red.strictMono ab
    · simp only [Fin.lt_def, Fin.val_castLE, Fin.val_natAdd]
      omega
    · omega
    · exact Nat.add_lt_add_left ab m
  have e := congrFun (orderEmbOfFin_unique (extend h s).rest em mono) (Fin.castLE h i)
  simpa [f, i.isLt, red] using e.symm

theorem extend_injective : Function.Injective (extend (m := m) h) := by
  intro x y e
  apply Subtype.ext
  exact Finset.map_injective _ (congrArg Subtype.val e)

end Shuffle

/-- An exposed cell has exactly the indicated relative order. -/
def Shows (h : k ≤ n) (q : Grid n k false) (p : Cell k false) : Prop :=
  ∀ i j, q.val (Fin.castLE h i) < q.val (Fin.castLE h j) ↔ p.val i < p.val j

theorem Shows.unique {h : k ≤ n} {q : Grid n k false} {p r : Cell k false}
    (hp : Shows h q p) (hr : Shows h q r) : p = r := by
  have mono : StrictMono (r.val ∘ p.val.symm) := by
    intro i j hij
    exact (hr _ _).mp ((hp _ _).mpr (by simpa))
  apply Subtype.ext
  apply Equiv.ext
  intro i
  simpa using (congrFun mono.eq_id (p.val i)).symm

/-- Two-cell multiplicities are independent of the rest of the staircase. -/
abbrev Edge (p : Cell m false) (r : Cell k false) :=
  {s : Shuffle m k k // LegalShuffle s p.val r.val}

def attachMove {h : k ≤ n} {q : Grid n k false} {r : Cell k false}
    (head : Shows h q r) {p : Cell m false} (s : Edge p r) : Move m false q := by
  refine ⟨(Shuffle.extend h s.val,p),?_⟩
  intro a b i j ab ij jb bi ia
  have hi := (Shuffle.extend h s.val).exposed h ia
  have hj := (Shuffle.extend h s.val).exposed h jb
  let x : Fin k := ⟨i,hi⟩
  let y : Fin k := ⟨j,hj⟩
  refine s.property a b x y ab ((head x y).mp ij) ?_ ?_ ?_
  · change (Shuffle.extend h s.val).red (Fin.castLE h y) < _ at jb
    rw [Shuffle.extend_red, Shuffle.extend_blue] at jb
    exact jb
  · change _ < (Shuffle.extend h s.val).red (Fin.castLE h x) at bi
    rw [Shuffle.extend_red, Shuffle.extend_blue] at bi
    exact bi
  · change (Shuffle.extend h s.val).red (Fin.castLE h x) < _ at ia
    rw [Shuffle.extend_red, Shuffle.extend_blue] at ia
    exact ia

theorem shows_advance {h : k ≤ n} {q : Grid n k false} {r : Cell k false}
    (head : Shows h q r) {p : Cell m false} (s : Edge p r) :
    Shows (Nat.le_add_right m n) (advance h q (attachMove head s)) p := by
  intro i j
  change (s.val.extend h).merge p.val q.val (Fin.castAdd n i) <
    (s.val.extend h).merge p.val q.val (Fin.castAdd n j) ↔ _
  rw [Shuffle.left, Shuffle.left, OrderEmbedding.lt_iff_lt]


/-- The grids contributing to a particular exposed shape. -/
abbrev Face (h : k ≤ n) (r : Cell k false) := {q : Grid n k false // Shows h q r}

/-- One edge multiplicity. -/
def multiplicity (p : Cell m false) (r : Cell k false) := Nat.card (Edge p r)

private def addCell (h : k ≤ n) (p : Cell m false)
    (z : Σ r : Cell k false, Edge p r × Face h r) :
    Face (Nat.le_add_right m n) p :=
  ⟨advance h z.2.2.val (attachMove z.2.2.property z.2.1),
    shows_advance z.2.2.property z.2.1⟩

theorem face_step (h : k ≤ n) (p : Cell m false) :
    ∑ r : Cell k false, multiplicity p r * Nat.card (Face h r) ≤
      Nat.card (Face (Nat.le_add_right m n) p) := by
  have inj : Function.Injective (addCell h p) := by
    rintro ⟨r,s,q⟩ ⟨r',s',q'⟩ e
    obtain ⟨es,_,eq⟩ := (s.val.extend h).unique p.val q.val.val (t := s'.val.extend h)
      (p' := p.val) (q' := q'.val.val) (congrArg (fun x ↦ x.val.val) e)
    have eq' : q.val = q'.val := Subtype.ext eq
    have er : r = r' := q.property.unique (eq'.symm ▸ q'.property)
    subst r'
    have es' : s = s' := Subtype.ext (Shuffle.extend_injective h es)
    have eq'' : q = q' := Subtype.ext eq'
    rw [es',eq'']
  have hcard := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sigma] at hcard
  simpa only [multiplicity, Nat.card_prod] using hcard

/-- Sum over the exposed shapes without a multiplicity cost. -/
theorem faces_le (h : k ≤ n) : ∑ p : Cell k false, Nat.card (Face h p) ≤ avCount n := by
  let f : (Σ p : Cell k false, Face h p) → Grid n k false := fun z ↦ z.2.val
  have inj : Function.Injective f := by
    rintro ⟨r,q⟩ ⟨r',q'⟩ e
    change q.val = q'.val at e
    have er : r = r' := q.property.unique (e.symm ▸ q'.property)
    subst r'
    rw [show q = q' from Subtype.ext e]
  rw [← Nat.card_sigma]
  exact (Nat.card_le_card_of_injective f inj).trans (grid_le false)

/-- The partition function for a fixed first shape and subsequent sizes. -/
def paths : List ℕ → {m : ℕ} → Cell m false → ℕ
  | [], _, _ => 1
  | k :: ks, _, p => ∑ r : Cell k false, multiplicity p r * paths ks r

theorem paths_le (ks : List ℕ) (p : Cell m false) :
    paths ks p ≤ Nat.card (Face (Nat.le_add_right m ks.sum) p) := by
  induction ks generalizing m with
  | nil =>
    simp only [paths, List.sum_nil, Nat.add_zero]
    let g : Grid m m false :=
      ⟨p.val,fun i j k l ij jk _ _ bc ca ↦ p.property.1 i j k ij jk k.isLt bc ca,
        p.property.1, p.property.2⟩
    have : Nonempty (Face (le_refl m) p) := ⟨⟨g,fun i j ↦ by simp [g]⟩⟩
    exact Nat.card_pos
  | cons k ks ih =>
    rw [paths, List.sum_cons]
    refine le_trans ?_ (face_step (Nat.le_add_right k ks.sum) p)
    exact sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (ih r)

/-- Total number of locally legal encodings, allowing arbitrary sizes. -/
def tilings : List ℕ → ℕ
  | [] => 1
  | m :: ks => ∑ p : Cell m false, paths ks p

/-- The product of local edge counts, summed over all shape choices, is
bounded by the ordinary permutation count for the total number of vertices. -/
theorem tilings_le (sizes : List ℕ) : tilings sizes ≤ avCount sizes.sum := by
  cases sizes with
  | nil => simp [tilings,avCount_0]
  | cons m ks =>
    rw [tilings, List.sum_cons]
    exact (sum_le_sum fun p _ ↦ paths_le ks p).trans (faces_le _)

end
end Domino

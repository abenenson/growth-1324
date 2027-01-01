module

public import Growth1324.Lower.MaskedJoins.Open

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps BlockRenewal
open scoped ENNReal Classical
noncomputable section

namespace Segment
variable {A H : Forest}

def skip (A H : Forest) : Segment A H :=
  ⟨⟨0,Nat.succ_pos _⟩,⟨⟨[],rfl⟩,⟨[],rfl,rfl,by simp [Required],by
    rintro _ _ _ ⟨l,v,e,_,_⟩
    simp at e⟩⟩⟩

theorem skip_iff (d : Segment A H) : d = skip A H ↔ d.front = [] := by
  constructor
  · rintro rfl; rfl
  intro f
  have len := d.spec.2.2.1.1
  rw [f] at len
  have m : d.mask = [] := List.length_eq_zero_iff.mp len
  have num := d.spec.2.2.1.2.1
  rw [m] at num
  have c : d.child = (skip A H).child := size_zero num.symm
  apply (unique (v := []) (s := []) c ?_).1
  rw [letters,m]
  rfl

theorem decreases {d : Segment A H} (ne : d ≠ skip A H) :
    size (d.active ++ d.tail) < size (A ++ H) := by
  have lt : size d.front ≠ 0 := fun h => ne (d.skip_iff.mpr (size_zero h))
  have eq := congrArg size d.spec.1
  rw [size_append d.front] at eq
  omega

theorem separate (f : Segment A H → ℝ≥0∞) :
    ∑' d, f d = f (skip A H) + ∑' d : {d : Segment A H // d ≠ skip A H}, f d.val := by
  rw [tsum_eq_add_tsum_ite (skip A H),← vol_sub (fun d => d ≠ skip A H) f]
  apply congrArg (f (skip A H) + ·)
  apply tsum_congr
  intro d
  by_cases e : d = skip A H <;> simp [e]

end Segment

abbrev Series (B : Library) := List (Index B) → ℝ≥0∞
namespace ReadingMap
variable {B : Library} (L : ReadingMap B) {h : ℝ}

def remnant (h : ℝ) (A H S : Forest) (p : Bool) : Series B :=
  fun J => rest h A H (L.row S J) (stops S J) p

def close (h : ℝ) (A H S : Forest) : Series B :=
  fun J => first h A H (L.row S J) (stops S J) false false

theorem close_start (hh : 0 < h) (A H : Forest) (I : Index B) (J : List (Index B)) :
    L.close h A H [] (I::J) = L.close h A H (L.forest I.val) J := by
  have sub := L.stops_sub [] (I::J)
  have sub' := L.stops_sub (L.forest I.val) J
  unfold close
  rw [L.row_cons] at sub ⊢
  have ne : L.forest I.val ≠ [] := by simpa [forest] using I.property.1
  generalize e : L.forest I.val = S at sub sub' ne ⊢
  cases S with
  | nil => contradiction
  | cons a S =>
    rw [← node_children a] at e sub sub' ⊢
    have sh (n : ℕ) : stops [] (I::J) (half (node (children a))+n) ↔ stops S J n := by
      rw [L.stops_cons I J _ (by rw [half_node]; omega),e,stops_pop]
    change (first h A H (node (children a) :: L.row S J) _ _ _) = _
    rw [first_y (G := L.row S J) hh sub sh]
    exact (first_y hh sub' (stops_pop _ S J)).symm

def moves (h : ℝ) (A H S D : Forest) : Series B :=
  fun J => ∑' d : {d : Segment A H // d ≠ Segment.skip A H},
    if d.val.child = D then L.remnant h d.val.active d.val.tail S true J else 0

theorem close_step (hh : 0 < h) (A H S D : Forest) (J : List (Index B)) :
    L.close h A H (node D::S) J = ENNReal.ofReal (offset h A) *
      ((if [] = D then L.remnant h A H S true J else 0) + L.moves h A H S D J) := by
  change first h A H (node D::L.row S J) _ _ _ = _
  rw [first_y (G := L.row S J) hh (L.stops_sub _ J) (stops_pop _ S J),Segment.separate]
  simp only [Segment.skip,Segment.active,Segment.tail,Segment.child,Nat.zero_sub,
    List.drop_zero,remnant,moves]

end ReadingMap
end
end Growth1324.Lower.MaskedJoins

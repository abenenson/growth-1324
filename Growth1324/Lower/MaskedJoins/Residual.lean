module

public import Growth1324.Lower.MaskedJoins.Skip

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.ReadingMap
open Growth1324.Forest.Trace TreeGaps BlockRenewal
open scoped ENNReal Classical
noncomputable section
variable {B : Library} (L : ReadingMap B) {h : ℝ} {A H S : Forest} {p : Bool}

theorem terminal (J : List (Index B)) :
    L.remnant h [] H [] p J = if H = [] ∧ J = [] then 1 else 0 := by
  have only (s : Bits) : Continue [] H (L.row [] J) (stops [] J) p s ↔
      H = [] ∧ J = [] ∧ s = [] := by
    rw [L.mask]
    constructor
    · rintro ⟨a,e⟩
      obtain rfl := e rfl rfl
      have j := join_iff.mpr a.1.1.1
      refine ⟨size_zero j.1.symm,?_,rfl⟩
      have eq := size_zero j.2.symm
      cases J with
      | nil => rfl
      | cons I J =>
        rw [L.row_cons] at eq
        simp [row,forest,I.property.1] at eq
    · rintro ⟨rfl,rfl,rfl⟩
      have leg : Legal [] [] [] := (eligible_iff.mp (Segment.skip [] []).spec.2.2.1).2
      refine ⟨⟨⟨leg,by simp [Required],True.intro⟩,?_⟩,fun _ _ => rfl⟩
      exact fun _ pre _ => .inl (List.prefix_nil.mp pre)
  unfold remnant rest vol
  rw [tsum_eq_single []]
  · by_cases e : H = [] ∧ J = []
    · obtain ⟨rfl,rfl⟩ := e
      rw [only]
      simp [bill,charge,offset,row,forest,shapes,cuts,tally]
    · simp [only,e]
  · exact fun s ne => by simp [only,ne]

def opening (h : ℝ) (A H S : Forest) (p : Bool) : Series B :=
  fun J => first h A H (L.row S J) (stops S J) p true

theorem enter (hh : 0 < h) (a : Tree) :
    L.opening h [] (a::H) S p =
      fun J => ENNReal.ofReal h⁻¹ * L.remnant h (children a) H S false J :=
  funext fun _ => first_root hh a

theorem promote_entry (hh : 0 < h) (a : Tree) :
    L.opening h (a::A) H S true = L.remnant h (promote (a::A)) H S false :=
  funext fun _ => first_active hh a

theorem no_open (a : Tree) : L.opening h (a::A) H S false = 0 :=
  funext fun _ => blocked a

theorem empty_open : L.opening h [] [] S p = 0 := funext fun _ => empty_x

theorem unmasked (ne : A ≠ [] ∨ S ≠ []) (J : List (Index B)) :
    L.remnant h A H S p J = L.opening h A H S p J + L.close h A H S J := by
  have eq : L.remnant h A H S p J = live h A H (L.row S J) (stops S J) p := by
    refine vol_congr (fun s => ?_) (fun _ _ => rfl)
    rw [L.mask]
    exact and_iff_left (fun a b => (ne.elim (· a) (· b)).elim)
  rw [eq,live_split,first_y_prev false]
  · rfl
  · rcases ne with a | b
    · left; simp [a]
    · right; simp [row,b]

/-- The part of a residual step that does not begin with another Y. -/
def base (h : ℝ) (A H S : Forest) (p : Bool) : Series B :=
  if A = [] ∧ S = [] then (fun J => if H = [] ∧ J = [] then 1 else 0)
  else L.opening h A H S p

def permit (A S : Forest) : ℝ := if A = [] ∧ S = [] then 0 else 1

theorem resume (A H S : Forest) (J : List (Index B)) :
    L.remnant h A H S p J =
      L.base h A H S p J + ENNReal.ofReal (permit A S) * L.close h A H S J := by
  by_cases e : A = [] ∧ S = []
  · obtain ⟨rfl,rfl⟩ := e
    simp [L.terminal,base,permit]
  · have ne : A ≠ [] ∨ S ≠ [] := not_and_or.mp e
    simp [L.unmasked ne,base,permit,e]

end
end Growth1324.Lower.MaskedJoins.ReadingMap

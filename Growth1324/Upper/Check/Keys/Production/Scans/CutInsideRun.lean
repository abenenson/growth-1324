import Growth1324.Upper.Check.Keys.Production.Scans.PieceInParts

/-! Cuts inside a run, with more runs behind it. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22
open Tile (Run Starts extent extent_append)

/-- A cut inside the bare keys of a run. -/
theorem cut_ones (a : Nat) (p : List Run) (m n x : Nat) (s : List Run) :
    Cut a (p++[⟨m,0⟩]) (⟨n,x⟩::s) (p++⟨m+n,x⟩::s) := by
  have len : extent (p++[⟨m,0⟩]) = extent p+m := by
    rw [extent_append]
    change extent p+(m+8*0+0) = _
    omega
  have e₁ (j : Nat) : a+extent p+(m+n)+8*j = a+extent (p++[⟨m,0⟩])+n+8*j := by
    rw [len]
    omega
  have e₂ : a+extent p+(m+n+8*x) = a+extent (p++[⟨m,0⟩])+(n+8*x) := by
    rw [len]
    omega
  constructor
  · rw [extent_append,len]
    change extent p+(m+n+8*x+extent s) = extent p+m+(n+8*x+extent s)
    omega
  · constructor
    · intro h
      obtain ⟨h,g,t⟩ := starts_append.mp h
      exact ⟨starts_append.mpr ⟨h,fun j hj => absurd hj (Nat.not_lt_zero j),True.intro⟩,
        fun j hj => cast (congrArg Head (e₁ j)) (g j hj),cast (congrArg (Starts · s) e₂) t⟩
    · rintro ⟨h,g,t⟩
      exact starts_append.mpr ⟨(starts_append.mp h).1,
        fun j hj => cast (congrArg Head (e₁ j).symm) (g j hj),
        cast (congrArg (Starts · s) e₂.symm) t⟩

/-- A cut inside the octets of a run. -/
theorem cut_octs (a : Nat) (p : List Run) (m x y : Nat) (s : List Run) :
    Cut a (p++[⟨m,x⟩]) (⟨0,y⟩::s) (p++⟨m,x+y⟩::s) := by
  have len : extent (p++[⟨m,x⟩]) = extent p+(m+8*x) := by
    rw [extent_append]
    change extent p+(m+8*x+0) = _
    omega
  have e₁ (j : Nat) : a+extent p+m+8*(x+j) = a+extent (p++[⟨m,x⟩])+0+8*j := by
    rw [len]
    omega
  have e₂ : a+extent p+(m+8*(x+y)) = a+extent (p++[⟨m,x⟩])+(0+8*y) := by
    rw [len]
    omega
  constructor
  · rw [extent_append,len]
    change extent p+(m+8*(x+y)+extent s) = extent p+(m+8*x)+(0+8*y+extent s)
    omega
  · constructor
    · intro h
      obtain ⟨h,g,t⟩ := starts_append.mp h
      exact ⟨starts_append.mpr ⟨h,fun j hj => g j (Nat.lt_of_lt_of_le hj (Nat.le_add_right x y)),
        True.intro⟩,fun j hj => cast (congrArg Head (e₁ j)) (g (x+j) (Nat.add_lt_add_left hj x)),
        cast (congrArg (Starts · s) e₂) t⟩
    · rintro ⟨h,g,t⟩
      obtain ⟨h,f,_⟩ := starts_append.mp h
      refine starts_append.mpr ⟨h,fun j hj => ?_,cast (congrArg (Starts · s) e₂.symm) t⟩
      by_cases k : j < x
      · exact f j k
      · have lt : j < x+y := hj
        have r := cast (congrArg Head (e₁ (j-x)).symm) (g (j-x) (by change j-x < y; omega))
        rw [show x+(j-x) = j by omega] at r
        exact r

end PriceKey

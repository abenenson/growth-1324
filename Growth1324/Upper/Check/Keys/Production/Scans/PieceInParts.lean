import Growth1324.Upper.Check.Keys.Production.Store.FullerStores

/-! A piece checked in parts. The parts meet, and their owner counts add up. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22
open Tile (Run Starts extent extent_append census census_add)

variable {J : Joint} {lab : Nat → Bool} {p q r : List Run} {a b c d v : Nat}

/-- The total extent agrees, and the octet head condition for `r` is equivalent to the two successive conditions for `p` and `q`. -/
structure Cut (a : Nat) (p q r : List Run) : Prop where
  len : extent r = extent p + extent q
  heads : Starts a r ↔ Starts a p ∧ Starts (a+extent p) q

theorem starts_append : Starts a (p++q) ↔ Starts a p ∧ Starts (a+extent p) q := by
  induction p generalizing a with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons r rs ih =>
    simp only [List.cons_append,Starts,ih,extent,Nat.add_assoc,and_assoc]

theorem starts_octets (a m x y : Nat) : Starts a [⟨m,x+y⟩] ↔
    Starts a [⟨m,x⟩] ∧ Starts (a+extent [⟨m,x⟩]) [⟨0,y⟩] := by
  change ((∀ j, j < x+y → Head (a+m+8*j)) ∧ True) ↔
    ((∀ j, j < x → Head (a+m+8*j)) ∧ True) ∧
      ((∀ j, j < y → Head (a+(m+8*x+0)+0+8*j)) ∧ True)
  constructor
  · rintro ⟨h,_⟩
    refine ⟨⟨fun j hj => h j (by omega),True.intro⟩,⟨fun j hj => ?_,True.intro⟩⟩
    have t := h (x+j) (by omega)
    rw [show a+m+8*(x+j) = a+(m+8*x+0)+0+8*j by omega] at t
    exact t
  · rintro ⟨⟨h,_⟩,⟨g,_⟩⟩
    refine ⟨fun j hj => ?_,True.intro⟩
    by_cases k : j < x
    · exact h j k
    · have t := g (j-x) (by omega)
      rw [show a+(m+8*x+0)+0+8*(j-x) = a+m+8*j by omega] at t
      exact t

/-- A cut between two runs. -/
theorem cut_append (a : Nat) (p q : List Run) : Cut a p q (p++q) :=
  ⟨extent_append p q,starts_append⟩

/-- A cut inside the octets of the last run. -/
theorem cut_octets (a : Nat) (p : List Run) (m x y : Nat) :
    Cut a (p++[⟨m,x⟩]) [⟨0,y⟩] (p++[⟨m,x+y⟩]) := by
  constructor
  · rw [extent_append,extent_append]
    change extent p + (m+8*(x+y)+0) = extent p + (m+8*x+0) + (0+8*y+0)
    omega
  · rw [starts_append (q := [⟨m,x+y⟩]),starts_append (q := [⟨m,x⟩]),extent_append,
      starts_octets (a+extent p) m x y,and_assoc,Nat.add_assoc]

/-- The scan of the whole accepts exactly when both parts do, and the counts add up. -/
theorem Cut.scan (t : Cut a p q r) (le : a + extent r ≤ 520198) (v : Nat) :
    joinScan J lab a r = some v ↔ ∃ c d, joinScan J lab a p = some c ∧
      joinScan J lab (a+extent p) q = some d ∧ c + d = v := by
  have len := t.len
  have first := planJ_iff (J := J) (lab := lab) (a := a) (ps := p) (by omega)
  have last := planJ_iff (J := J) (lab := lab) (a := a+extent p) (ps := q) (by omega)
  simp only [joinScan_eq]
  rw [planJ_iff le,t.heads]
  constructor
  · rintro ⟨⟨⟨s,e⟩,all⟩,own⟩
    refine ⟨_,_,(first _).mpr ⟨⟨s,fun i l u => all i l (by omega)⟩,rfl⟩,
      (last _).mpr ⟨⟨e,fun i l u => all i (by omega) (by omega)⟩,rfl⟩,?_⟩
    rw [own,len,census_add]
  · rintro ⟨c,d,hc,hd,sum⟩
    obtain ⟨⟨s,f⟩,x⟩ := (first _).mp hc
    obtain ⟨⟨e,g⟩,y⟩ := (last _).mp hd
    refine ⟨⟨⟨s,e⟩,fun i l u => ?_⟩,?_⟩
    · by_cases h : i < a+extent p
      · exact f i l h
      · exact g i (by omega) (by omega)
    · rw [← sum,x,y,len,census_add]

theorem Cut.sum (t : Cut a p q r) (le : a + extent r ≤ 520198) (e : a + extent p = b)
    (h : joinScan J lab a p = some c) (g : joinScan J lab b q = some d) (s : c + d = v) :
    joinScan J lab a r = some v := by
  subst e
  exact (t.scan le v).mpr ⟨c,d,h,g,s⟩

/-- A refused first part refuses the whole. -/
theorem Cut.refuse_first (t : Cut a p q r) (le : a + extent r ≤ 520198)
    (no : joinScan J lab a p = none) : joinScan J lab a r = none := by
  cases h : joinScan J lab a r with
  | none => rfl
  | some v =>
    obtain ⟨_,_,x,_,_⟩ := (t.scan le v).mp h
    rw [no] at x
    cases x

/-- A refused last part refuses the whole. -/
theorem Cut.refuse_last (t : Cut a p q r) (le : a + extent r ≤ 520198) (e : a + extent p = b)
    (no : joinScan J lab b q = none) : joinScan J lab a r = none := by
  subst e
  cases h : joinScan J lab a r with
  | none => rfl
  | some v =>
    obtain ⟨_,_,_,x,_⟩ := (t.scan le v).mp h
    rw [no] at x
    cases x

end PriceKey
